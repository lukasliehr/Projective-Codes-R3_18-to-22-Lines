import Lines.GenText
import Lines.Fam18K

/-! # 22 lines, family 4: 32 classes, the root has the degree 4, Init only

Degrees 4, 5, 6, 7, 8, largest numbers 5, 9, 19, 5, 1; 95 root stars `Ws` in the order of the search, 102 stars that do not occur. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L22.F4
open Lines.Gen
gen_data "dLdTrNRQccc8fZTMpgF8mPbVURrYkKK4DYErxmmoohFbSziKaUbzuiXC+Q2cqYPo5ivA8avp38FQhWovEUwDeyXACFEUETimd2vD6V1igdGG+kZ/P7/5/sZKn4avIhWjaffNuVORRvf3ao/g37XHLPYouDGaVzv7yzL7UJ/zHKaXsVu91jzTXUdxno1htfe+/2Dj9TXwYvVSa8rJN2/DJdMfMm3MVrmwMVLbv7k4/9z/fo9t2z4S971LyzNXsjNXXz9nNdzuLG5GHZxcRmcz5ya+slO7wGdGeITB5kiKL1/0z/n/47/Skv9VT9uIdXI/bic85dWJ+/XHn1z3/fp7CjWO1M37uP61p1EpMBag+YhCxOJWELhVxpxaoHOL+Y8p28NJ5DLZnXk5FtrrScd4Gb6KxmBbHSdTe9xWYAGitt1L7nH6i1wGYAWH9xWYImGbitxM29hzjLWD9x6YA2GzgNxQsaVOHYNcDoH2A9x0YdMwmnpZfZeGM0mfi7ieYDMAbh1Rfbexa1IPoHmm4PD7YzLxbjdw6oPmh13EDt1XDiz6aihYAxbjB+UPM33Gnn3BL78g7vUito/m+W12021O0O1uM9R0u1e0e1+0+1B0B1o6Q6wKrOiGTHVHTHfQ/E6k6U606MKnOrGXnX51EqgKqS6i6S6y6Kqsc1V1Uqiqqplnuuuhulqrbr7oZ0sqht/D"
def F : FamD := ⟨22, 8, 70368744177660, 17592186044416, 1, 1, [4, 5, 6, 7, 8], 4, Z, G, 64, 4, 5, TB, 4294967295, 6826409329146190777231020557630664536649235352991601271235125380817343745649875153790623938925722665464819674586539682670561942898339637456842625926807463172182574816750083655620390086116631791330687414303798159322710925828423680, 8889000, 2697848, dict, rk⟩
def Ws : List (List Nat) := [[4, 4, 4, 4], [4, 4, 4, 5], [4, 4, 4, 6], [4, 4, 4, 7], [4, 4, 4, 8], [4, 4, 5, 5], [4, 4, 5, 6], [4, 4, 5, 7], [4, 4, 5, 8], [4, 4, 6, 6], [4, 4, 6, 7], [4, 4, 6, 8], [4, 4, 7, 7], [4, 4, 7, 8], [4, 5, 4, 5], [4, 5, 4, 6], [4, 5, 4, 7], [4, 5, 4, 8], [4, 5, 5, 5], [4, 5, 5, 6], [4, 5, 5, 7], [4, 5, 5, 8], [4, 5, 6, 5], [4, 5, 7, 5], [4, 5, 8, 5], [4, 6, 4, 6], [4, 6, 4, 7], [4, 6, 4, 8], [4, 7, 4, 7], [4, 7, 4, 8], [7, 7, 7, 8], [4, 5, 6, 6], [4, 5, 6, 7], [4, 5, 7, 6], [4, 5, 6, 8], [4, 5, 7, 7], [4, 5, 8, 6], [4, 5, 8, 7], [4, 5, 7, 8], [4, 6, 5, 6], [4, 6, 5, 8], [4, 6, 5, 7], [4, 6, 6, 6], [4, 6, 6, 8], [4, 6, 6, 7], [4, 6, 7, 6], [4, 6, 7, 7], [4, 6, 8, 6], [4, 6, 7, 8], [4, 6, 8, 7], [4, 7, 5, 8], [4, 7, 5, 7], [4, 7, 6, 7], [4, 7, 6, 8], [4, 7, 7, 8], [4, 7, 8, 7], [4, 7, 7, 7], [5, 5, 5, 5], [5, 5, 5, 6], [5, 5, 5, 7], [5, 5, 5, 8], [5, 5, 6, 6], [5, 5, 6, 7], [5, 5, 6, 8], [5, 6, 5, 6], [5, 5, 7, 8], [5, 5, 7, 7], [5, 6, 5, 7], [5, 6, 5, 8], [5, 6, 6, 6], [5, 6, 6, 8], [5, 6, 7, 6], [5, 6, 6, 7], [5, 6, 7, 8], [5, 7, 5, 7], [5, 7, 5, 8], [5, 6, 8, 6], [5, 6, 8, 7], [5, 7, 6, 8], [5, 7, 7, 8], [5, 7, 8, 7], [5, 7, 6, 7], [5, 6, 7, 7], [6, 6, 6, 6], [5, 7, 7, 7], [6, 6, 6, 8], [6, 6, 7, 8], [6, 7, 6, 8], [6, 6, 6, 7], [6, 7, 7, 8], [6, 7, 8, 7], [7, 7, 7, 7], [6, 7, 7, 7], [6, 7, 6, 7], [6, 6, 7, 7]]
end L22.F4
end
