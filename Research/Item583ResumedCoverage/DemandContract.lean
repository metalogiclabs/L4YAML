import L4YAML.Proofs.Production.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.StreamAccum.Item583DemandContract
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.StreamAccum

/-- Exactly the unindexed existential in the current migration candidate. -/
def Uniform (sp_start : SurfPos) (nv : Nat) (sp_e : SurfPos)
    (ks : List FrameLevel) : Prop :=
  (∀ fr ∈ ks, fr.width ≤ nv) ∧
  ∀ sp_i sp_c : SurfPos, SIndent nv sp_e sp_i → GLit ':' sp_i sp_c →
    ∀ sp_w : SurfPos, SBlockIndented nv .blockOut sp_c sp_w →
    ResumeFrames (SLYamlStream sp_start) (FrameLevel.map nv :: ks) sp_w

/-- Merely allowing more frames does not strengthen the old obligation. -/
theorem unindexed_iff_legacy {sp_start sp_e : SurfPos} {nv : Nat} :
    (∃ ks, Uniform sp_start nv sp_e ks) ↔ ExplValueLine sp_start nv sp_e := by
  constructor
  · rintro ⟨ks, _, route⟩
    intro sp_i sp_c h_iv h_lit sp_w h_sbi
    exact ResumeFrames.one (fun sp_end h_tail =>
      ((route sp_i sp_c h_iv h_lit sp_w h_sbi).level_inv sp_end h_tail).close)
  · intro h
    exact ⟨[], fun _ hm => absurd hm List.not_mem_nil, h⟩

/-- The demanded list and its grammatical route are ONE existential witness.
    The state here is the actual value opener's post-dispatch state, not a
    hypothetical scanner state picked after the fact. -/
def DemandCovered (s : ScannerState) (sp_start : SurfPos) (nv : Nat)
    (sp_e : SurfPos) : Prop :=
  ∃ ks, Uniform sp_start nv sp_e ks ∧
    IndentStackCover.Covered 0 (FrameLevel.map nv :: ks) s

theorem singleton_loses_lower {s : ScannerState} {e : IndentEntry} {nv : Nat}
    (hm : e ∈ s.indents) (hmap : e.isSequence = false)
    (hnn : (0 : Int) ≤ e.column) (hlt : e.column.toNat < nv) :
    ¬ IndentStackCover.Covered 0 [FrameLevel.map nv] s := by
  intro hc
  have h := hc e hm hmap (by simpa using hnn)
  have he : FrameLevel.map e.column.toNat = FrameLevel.map nv := List.mem_singleton.mp h
  exact (Nat.ne_of_lt hlt) (FrameLevel.map_inj.mp he)

/-- A covered, uniform witness can spend its actual lower map after ANY
    admissible value completion. Coverage alone would not supply this route. -/
theorem spendDemand {s : ScannerState} {sp_start sp_e : SurfPos} {nv : Nat}
    (h : DemandCovered s sp_start nv sp_e)
    {e : IndentEntry} (hm : e ∈ s.indents)
    (hmap : e.isSequence = false) (hnn : (0 : Int) ≤ e.column) :
    ∃ ks : List FrameLevel, Uniform sp_start nv sp_e ks ∧
      FrameLevel.map e.column.toNat ∈ FrameLevel.map nv :: ks ∧
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_e sp_i → GLit ':' sp_i sp_c →
      ∀ sp_w : SurfPos, SBlockIndented nv .blockOut sp_c sp_w →
      ∃ ks', ResumeWidths (FrameLevel.map nv :: ks) ks' e.column.toNat ∧
        ∀ sp_end, SCompactMapTail e.column.toNat sp_w sp_end →
          ResumeFrames (SLYamlStream sp_start) ks' sp_end := by
  obtain ⟨ks, hu, hc⟩ := h
  have hmem := hc e hm hmap (by simpa using hnn)
  exact ⟨ks, hu, hmem, fun sp_i sp_c hi hl sp_w hv =>
    (hu.2 sp_i sp_c hi hl sp_w hv).resumeAt hmem⟩

#print axioms unindexed_iff_legacy
#print axioms singleton_loses_lower
#print axioms spendDemand
end L4YAML.Proofs.StreamAccum.Item583DemandContract
