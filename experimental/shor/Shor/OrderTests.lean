import Shor.Certificate
namespace Shor.Cyclo.Tests

def one : RealWord := ⟨0,Coord.lit 0 1,0⟩
def two : RealWord := ⟨0,Coord.lit 0 2,0⟩
def half : RealWord := ⟨0,Coord.lit 0 1,1⟩
def root2 : RealWord := ⟨1,Coord.gen 1,0⟩
def rootNext : RealWord := ⟨2,Coord.gen 2,0⟩
def root2Sq : RealWord := ⟨1,Coord.times 1 (Coord.gen 1) (Coord.gen 1),0⟩

example : RealWord.lessEq one root2 = true := by decide
example : RealWord.lessEq root2 one = false := by decide
example : RealWord.lessEq root2 rootNext = true := by decide
example : RealWord.lessEq rootNext root2 = false := by decide
example : RealWord.lessEq root2Sq two = true := by decide
example : RealWord.lessEq two root2Sq = true := by decide
example : RealWord.lessEq half one = true := by decide
example : RealWord.lessEq one half = false := by decide

-- Q=4, N=3, a=2, r=2. Small check outside the sufficient Q≥N² condition.
example : checkBound 1 3 2 2 = true := by decide
example : RealWord.lessEq (probabilityWord 1 3 2 2) half = true := by decide
example : RealWord.lessEq half (probabilityWord 1 3 2 2) = true := by decide
end Shor.Cyclo.Tests
