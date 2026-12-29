#!/usr/bin/env python3
"""Fetch the archives of the certificates, unpack them, and compare all files of the Lean code with the manifests.

    python3 unpack.py              all cases: fetch the archives, unpack them, then check all files
    python3 unpack.py 18           only the case of 18 lines and the common library
    python3 unpack.py --check      only check the files; also with a list of cases
    python3 unpack.py --clean      remove the unpacked files again, the archives stay; also with a list of cases

If the proof of a case uses the library of another case, then the archives of both are fetched and unpacked.

The data modules of the case of n lines are stored in archives <Name>.tar.xz. They are files of the release
`certificates` of this repository, where they have the names n-Lines-<Name>.tar.xz. This program puts them into the
folder n-Lines/Certificates and compares each with the SHA-256 value in n-Lines/Certificates/ARCHIVES.sha256.
An archive that lies there already, under one of the two names, is not fetched again. The program fetches with the
GitHub command line program `gh` if it is there, and otherwise from the public address of the release; the
option --repo OWNER/NAME names the repository, if this folder is not a clone of it. The archives can also be
downloaded in a browser and put into the folders.

Lean needs the data modules as .lean files in n-Lines/LeanCode/L<n>. This program writes these files, together with
the .bin files that some of the modules read. The names in an archive are the paths from the folder n-Lines.
The file n-Lines/Certificates/MANIFEST.sha256 holds the SHA-256 of every module and of every .bin file of the case in
its unpacked form, and LeanCode/MANIFEST.sha256 holds those of the common library. All lists have the format of
sha256sum. The program needs Python 3 and its standard library only.
"""
import argparse
import glob
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tarfile
import urllib.request
from concurrent.futures import ProcessPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
# a case whose proof uses the library of another case: the modules of both are unpacked
NEEDS = {20: [21, 22], 21: [22]}
# the release of this repository with the archives
RELEASE = "certificates"


def places(part):
    """The folder of a part (a number of lines, or 0 for the common library), its manifest, and its archives."""
    folder = os.path.join(ROOT, "%d-Lines" % part if part else "LeanCode")
    data = os.path.join(folder, "Certificates")
    return folder, os.path.join(data if part else folder, "MANIFEST.sha256"), sorted(glob.glob(os.path.join(data, "*.tar.xz")))


def manifest(path):
    entries = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            digest, name = line.rstrip("\n").split("  ", 1)
            entries[name] = digest
    return entries


def digest_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def repository(given):
    """OWNER/NAME of the repository: the option --repo, or the origin of this clone."""
    if given:
        return given
    if shutil.which("git"):
        url = subprocess.run(["git", "-C", ROOT, "remote", "get-url", "origin"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True).stdout
        found = re.search(r"github\.com[:/]([\w.-]+/[\w.-]+?)(?:\.git)?/?\s*$", url)
        if found:
            return found.group(1)
    return None


def fetch(part, given):
    """Get the archives of a case that are not there yet, and compare all archives of the case with the list."""
    folder = os.path.join(ROOT, "%d-Lines" % part, "Certificates")
    listed = manifest(os.path.join(folder, "ARCHIVES.sha256"))
    wrong = []
    for name, digest in listed.items():
        path = os.path.join(folder, name)
        asset = "%d-Lines-%s" % (part, name)
        if not os.path.exists(path) and os.path.exists(os.path.join(folder, asset)):
            os.replace(os.path.join(folder, asset), path)
        if not os.path.exists(path):
            repo = repository(given)
            if repo is None:
                sys.exit("The archive %s is missing. Name the repository of the release with --repo OWNER/NAME, or put the "
                         "file %s of the release `%s` into %s." % (name, asset, RELEASE, folder))
            print("fetching %s" % asset, flush=True)
            if shutil.which("gh"):
                done = subprocess.run(["gh", "release", "download", RELEASE, "--repo", repo, "--pattern", asset, "--output", path + ".part", "--clobber"])
                good = done.returncode == 0
            else:
                try:
                    url = "https://github.com/%s/releases/download/%s/%s" % (repo, RELEASE, asset)
                    with urllib.request.urlopen(url) as source, open(path + ".part", "wb") as target:
                        shutil.copyfileobj(source, target, 1 << 20)
                    good = True
                except OSError as error:
                    print("  %s" % error, file=sys.stderr)
                    good = False
            if not good:
                sys.exit("The archive %s could not be fetched. Put the file %s of the release `%s` of this repository into %s." % (name, asset, RELEASE, folder))
            os.replace(path + ".part", path)
        if digest_of(path) != digest:
            wrong.append(path)
    if wrong:
        sys.exit("Nothing of the case of %d lines was unpacked. These archives differ from ARCHIVES.sha256: %s" % (part, ", ".join(wrong)))
    print("%d lines: %d archives, all with the SHA-256 values of ARCHIVES.sha256." % (part, len(listed)), flush=True)


def restore(job):
    """Write one file of an archive in its original form, if it has the digest of the manifest."""
    path, name, digest, data = job
    if hashlib.sha256(data).hexdigest() != digest:
        return "%s differs from the manifest" % name
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path + ".part", "wb") as f:
        f.write(data)
    os.replace(path + ".part", path)
    return None


def members(part, clean, errors, count):
    """The files of the archives of a part that are not there yet; with `clean` the files are removed."""
    folder, listed, archives = places(part)
    entries = manifest(listed)
    for archive in archives:
        with tarfile.open(archive, "r:xz") as tar:
            for member in tar:
                name = member.name
                if name not in entries or not member.isfile():
                    errors.append("%s: %s is not in the manifest" % (archive, name))
                    continue
                path = os.path.join(folder, *name.split("/"))
                if clean:
                    if os.path.exists(path):
                        os.remove(path)
                        count[0] += 1
                elif not (os.path.exists(path) and digest_of(path) == entries[name]):
                    count[0] += 1
                    yield path, name, entries[name], tar.extractfile(member).read()


def check(job):
    path, digest = job
    if not os.path.exists(path):
        return "missing: " + os.path.relpath(path, ROOT)
    if digest_of(path) != digest:
        return "differs from the manifest: " + os.path.relpath(path, ROOT)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("cases", nargs="*", type=int, metavar="N", help="numbers of lines (default: all cases)")
    parser.add_argument("--check", action="store_true", help="only compare the files with the manifests")
    parser.add_argument("--clean", action="store_true", help="remove the unpacked files")
    parser.add_argument("--repo", metavar="OWNER/NAME", help="the repository with the release (default: the origin of this clone)")
    parser.add_argument("--jobs", type=int, default=os.cpu_count(), help="number of processes")
    args = parser.parse_args()
    there = sorted(int(re.search(r"(\d+)-Lines$", p).group(1)) for p in glob.glob(os.path.join(ROOT, "*-Lines")))
    if [n for n in args.cases if n not in there]:
        sys.exit("This repository has the cases %s." % ", ".join(map(str, there)))
    cases = sorted(set(args.cases or there))
    if not args.clean:
        cases = sorted(set(cases).union(*[NEEDS.get(n, []) for n in cases]))
    print("Cases: %s." % ", ".join(map(str, cases)))
    parts = cases if args.clean and args.cases else [0] + cases
    errors, count = [], [0]
    with ProcessPoolExecutor(args.jobs) as pool:
        if not args.check:
            for part in parts:
                if part and not args.clean:
                    fetch(part, args.repo)
            for part in parts:
                waiting = []
                for job in members(part, args.clean, errors, count):
                    waiting.append(pool.submit(restore, job))
                    if len(waiting) >= 8 * args.jobs:  # do not read ahead without a limit
                        errors += [e for e in [waiting.pop(0).result()] if e]
                errors += [e for e in [w.result() for w in waiting] if e]
            print("%d files %s." % (count[0], "removed" if args.clean else "written"))
        if not args.clean:
            jobs = [(os.path.join(places(part)[0], *name.split("/")), digest) for part in parts for name, digest in manifest(places(part)[1]).items()]
            errors += [e for e in pool.map(check, jobs, chunksize=16) if e]
            if not errors:
                print("All %d files agree with the manifests." % len(jobs))
    for e in errors[:20]:
        print(e, file=sys.stderr)
    if errors:
        sys.exit("%d errors." % len(errors))


if __name__ == "__main__":
    main()
