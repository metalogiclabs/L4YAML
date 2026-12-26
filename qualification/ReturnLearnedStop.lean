import ReturnLearn
import ReturnSelection
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Acceptance L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf
open ScalarLearning
namespace L4YAML.Tests.Guards.ReturnLearnedStop

def separates (m : Nat) : Prop :=
  (17 &&& m) ≠ (16 &&& m) ∧ (22 &&& m) ≠ (20 &&& m) ∧
  (22 &&& m) ≠ (18 &&& m) ∧ (24 &&& m) ≠ (16 &&& m) ∧
  (24 &&& m) ≠ (8 &&& m) ∧ (40 &&& m) ≠ (8 &&& m)
lemma minimum : ∀ m : Fin 256, separates m.val ↔ m.val &&& 63 = 63 := by
  unfold separates
  decide +kernel

def predict (code : Nat) : Bool :=
  [1,6,24,40].any fun m => code &&& m == m

lemma truth : ∀ a b c d e f g h : Bool,
    predict (bit a 1 + bit b 2 + bit c 4 + bit d 8 + bit e 16 + bit f 32 + bit g 64 + bit h 128) =
    (a || b && c || d && e || d && f) := by decide +kernel

lemma sound {xs : List Char} {w : String} (h : predict (features w xs)=true) :
    PlainStopOk false (!w.isEmpty) xs := by
  unfold features at h
  simp only [truth] at h
  cases xs with
  | nil => trivial
  | cons c xs =>
    cases xs <;> simp [PlainStopOk] at h ⊢ <;> grind

/- The grammar may take another ordinary plain character, or a hash
   only with no intervening white. This is the cursor after whitening. -/
def More (w : String) (p : SurfPos) : Prop :=
  (∃ z, SNsPlainChar .flowOut p z) ∨ (w.isEmpty=true ∧ p.chars.head?=some '#')

lemma safe {c : Char} (hc : isPrintableProp c) (hb : c≠'\uFEFF') (h : isBlankBool c≠true) :
    isNsPlainSafe .flowOut c := by
  have h : ¬isBlankProp c := fun a => h ((isBlank_iff c).mpr a)
  exact ⟨fun a => h (.inr a),fun a => h (.inl a),hc,hb⟩

lemma maximal (w : String) (p : SurfPos)
    (valid : ∀ c ∈ p.chars.take 2, isPrintableProp c ∧ c≠'\uFEFF')
    (trim : ∀ c, p.chars.head?=some c → isBlankBool c≠true) :
    predict (features w p.chars)=true ↔ ¬ More w p := by
  constructor
  · intro h hm
    have hs := sound h
    rcases hm with ⟨z,hz⟩|⟨hw,hh⟩
    · cases hz with
      | safe ch rest col hc hn hh =>
        have hsafe := ReturnImplicit.safe_block_bool (.inr rfl) hc
        simp [PlainStopOk,hsafe,hn,hh] at hs
      | colonSafe prev next rest col hc =>
        have hnb : isBlankBool next ≠ true := fun h => ((isBlank_iff next).mp h).elim hc.2.1 hc.1
        simp [PlainStopOk,hnb] at hs
        exact absurd hs.1 (by decide)
    · obtain ⟨xs,k⟩ := p
      cases xs with
      | nil => cases hh
      | cons ch rest =>
        simp at hh
        subst ch
        simp [PlainStopOk,hw] at hs
        exact absurd hs.1 (by decide)
  · intro h
    apply Classical.byContradiction
    intro no
    have bad := Bool.eq_false_iff.mpr no
    unfold features at bad
    simp only [truth] at bad
    apply h
    obtain ⟨xs,k⟩ := p
    cases xs with
    | nil => simp at bad
    | cons c cs =>
      by_cases hh : c='#'
      · subst c
        right
        simp at bad
        exact ⟨by simp [bad],rfl⟩
      left
      by_cases hc : c=':'
      · subst c
        cases cs with
        | nil => simp at bad
        | cons d ds =>
          have hd := valid d (by simp)
          exact ⟨_,.colonSafe .flowOut 'x' d ds k (safe hd.1 hd.2 (by intro hd; simp [hd] at bad))⟩
      have hval := valid c (by simp)
      exact ⟨_,.safe .flowOut c cs k (safe hval.1 hval.2 (trim c rfl)) hc hh⟩

#print axioms minimum
#print axioms maximal
open L4YAML.Tests.Guards.ReturnSelection
open L4YAML.Tests.Guards.Section77Residual

/- No scanner endpoint is supplied. The final inline decision is
   a grammar maximality check on at most two characters. -/
def MaximalAt (w : String) (p : SurfPos) : Prop :=
  (∀ c ∈ p.chars.take 2, isPrintableProp c ∧ c≠'\uFEFF') ∧
  (∀ c, p.chars.head?=some c → isBlankBool c≠true) ∧ ¬More w p

def SourcePlain (p : ScannerState) (_ : Char) (q r : SurfPos) : Prop :=
  SForbiddenFree q r ∧
    ((∃ n, SNsPlain n .blockKey q r ∧ KeyFollow r) ∨
     ∃ n z, ∃ w : String, SNsPlain n .flowOut q r ∧ (n : Int)>p.currentIndent ∧
       GStar SSWhite r z ∧ ((!w.isEmpty)=true → z.chars.length < r.chars.length) ∧
       (MaximalAt w z ∨ ReturnRollback.Stop n (max 0 (p.currentIndent+1)).toNat z))

lemma selected (h : Select scanPlainScalar SourcePlain) : Select scanPlainScalar Plain := by
  intro i hm s p t c path hz ht hp hn hd hs out ho
  obtain ⟨q,r,k,y,v,hc,⟨hf,hg⟩,htail⟩ := h i hm s p t c path hz ht hp hn hd hs out ho
  refine ⟨q,r,k,y,v,hc,⟨hf,?_⟩,htail⟩
  rcases hg with hk|⟨n,z,w,hr,hi,hw,hl,hend⟩
  · exact .inl hk
  refine .inr ⟨n,z,!w.isEmpty,hr,hi,hw,hl,?_⟩
  rcases hend with ⟨hv,ht,hn⟩|hb
  · exact .inl (sound ((maximal w z hv ht).mpr hn))
  · exact .inr hb

lemma scalar_alignment (hp : Select scanPlainScalar SourcePlain) (hb : Select scanBlockScalar Block) :
    ReturnScalar.Scalars := scalars (selected hp) hb
lemma flow_end (hp : Select scanPlainScalar SourcePlain) (hb : Select scanBlockScalar Block) :
    IffGapCensus.ScansAt 33 := leaf33 (selected hp) hb
lemma all_windows (hp : Select scanPlainScalar SourcePlain) (hb : Select scanBlockScalar Block) :
    Section77 ↔ ∀ k, k ∈ remainingScans → Window k := windows (selected hp) hb
#print axioms scalar_alignment
#print axioms flow_end
#print axioms all_windows
end L4YAML.Tests.Guards.ReturnLearnedStop
