import StreamDistinctions
import StreamCensus
open L4YAML L4YAML.Scanner StreamDistinctions
open L4YAML.Tests.Guards.StreamCensus
namespace StreamMemory

/-- Replace the input by its unconsumed suffix. Erase only the named historical fields. -/
def forget (k : Nat) (s : ScannerState) : ScannerState :=
  let t := {s with input := String.Pos.Raw.extract s.input ⟨s.offset⟩ s.input.rawEndPos}
  match k with
  | 0 => t
  | 36 => {t with tokens := #[]}
  | 41 | 19 => {t with tokens := #[], definedAnchors := #[]}
  | 42 => {t with tokens := #[], simpleKey := {}}
  | 25 | 26 => {t with tokens := #[], simpleKey := {}, indents := #[], implicitValueLine := none}
  | _ => {t with tokens := #[], indents := #[], pendingKeys := #[], explicitKeyCol := -1, explicitKeyLine := none}

def snapshot (k : Nat) (x : String) (n : Nat) :=
  (seek n (seed x) (n+1)).map (forget k)

/-- One ASCII byte in the consumed prefix changed. -/
def change (x y : String) (n j : Nat) : Bool :=
  x.length == x.utf8ByteSize && y.length == y.utf8ByteSize && j < n && n ≤ x.length &&
  x.toList[j]? != y.toList[j]? && x.toList.set j (y.toList[j]?.getD ' ') == y.toList

def Loss (k : Nat) := ∃ (x y : String) (n j : Nat), change x y n j = true ∧
  Witness k 5 x y n n ∧ snapshot k x n = snapshot k y n

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
deriving instance DecidableEq for Positioned, IndentEntry, SimpleKeyState, ScannerState
theorem loss30 : Loss 30 := by
  refine ⟨"? :\n:", "- :\n:", 3, 0, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
#print axioms loss30
theorem loss36 : Loss 36 := by
  refine ⟨"- !\n  :", "- a\n  :", 3, 2, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
#print axioms loss36
theorem loss25 : Loss 25 := by
  refine ⟨"- - -", "- : -", 3, 2, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
#print axioms loss25
theorem loss26 : Loss 26 := by
  refine ⟨"- - :", "- : :", 3, 2, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
#print axioms loss26
theorem loss0 : Loss 0 := by
  refine ⟨"- x: y", "-\tx: y", 3, 1, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
#print axioms loss0
theorem loss41 : Loss 41 := by
  refine ⟨"-\n &a :\n  *a", "-\n &b :\n  *a", 7, 4, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
#print axioms loss41
theorem loss19 : Loss 19 := by
  refine ⟨"&t !t", "!t !t", 2, 0, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
#print axioms loss19
theorem loss42 : Loss 42 := by
  refine ⟨"? !\n x: y", "? a\n x: y", 6, 2, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
#print axioms loss42

theorem all_loss (k : Nat) (hk : k ∈ (residual ++ [42])) : Loss k := by
  have he : residual ++ [42] = [0,19,25,26,30,36,41,42] := by decide
  rw [he] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact loss0
  exact loss19
  exact loss25
  exact loss26
  exact loss30
  exact loss36
  exact loss41
  exact loss42

theorem necessary (k : Nat) (hk : k ∈ (residual ++ [42])) :
    ¬∃ f : ScannerState → Bool, ∀ x n s, snapshot k x n = some s → (f s=true ↔ result x=some k) := by
  obtain ⟨x,y,n,j,_,⟨hx,_,ha,hb⟩,h⟩ := all_loss k hk
  have hn : (snapshot k x n).isSome=true := by
    unfold snapshot
    unfold viewAt at hx
    cases he : seek n (seed x) (n+1) <;> simp_all
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp hn
  rintro ⟨f,hf⟩
  have he := (hf x n s hs).mp ((hf y n s (h.symm.trans hs)).mpr hb)
  rw [ha] at he
  cases he
#print axioms necessary
end StreamMemory
