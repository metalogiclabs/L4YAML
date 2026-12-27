import L4YAML.Proofs.Serialization.TraceOf.UniqueStream
import L4YAML.Proofs.Coupling.CouplingBridge
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
namespace L4YAML.Tests.Guards.SkipLineSound

def Good (cs : List Char) : Prop :=
  ∀ c ∈ cs, c = '\n' ∨ c = '\r' ∨ isNbChar c

lemma Good.tail {c : Char} {r : List Char} (ok : Good (c :: r)) : Good r :=
  fun d hd => ok d (List.mem_cons_of_mem _ hd)

/-- A comment which leads to later content at column zero consumes a
full line break; collect its exact grammar span. -/
lemma comment_to_break (cs : List Char) (col : Nat) (ok : Good cs)
    (hn : (skip true cs col).chars ≠ []) :
    ∃ q r : SurfPos, GStar SCommentChar ⟨cs,col⟩ q ∧ SBComment q r ∧
      r.col = 0 ∧ r.chars.length < cs.length ∧
      skipSep r = skip true cs col ∧ Good r.chars := by
  induction cs generalizing col with
  | nil => simp [skip] at hn
  | cons c rest ih =>
    by_cases h : c = '\n' ∨ c = '\r'
    · rcases h with rfl | rfl
      · exact ⟨_,⟨rest,0⟩,.nil _,.break _ _ (.lf _ _),rfl,by simp,rfl,ok.tail⟩
      · exact ⟨_,⟨rest,0⟩,.nil _,.break _ _ (.cr _ _),rfl,by simp,rfl,ok.tail⟩
    · have hh : isCommentTextChar c := by
        rcases ok c (by simp) with hl | hr | hc
        · exact (h (.inl hl)).elim
        · exact (h (.inr hr)).elim
        · exact hc
      have hn' : (skip true rest (col+1)).chars ≠ [] := by simpa [skip,h,nb_comment hh] using hn
      obtain ⟨q,r,hg,hb,hc,hlen,he,good⟩ := ih (col+1) ok.tail hn'
      exact ⟨q,r,.cons _ _ _ (.mk _ _ _ hh) hg,hb,hc,by simp;omega,by simpa [skip,h,nb_comment hh] using he,good⟩

/-- Greedy inline whitespace removal preserves the separator skip, with
a grammar proof of its prefix and an exact column/length relationship. -/
lemma split_white (cs : List Char) (col : Nat) :
    ∃ m : SurfPos, GStar SSWhite ⟨cs,col⟩ m ∧ skipSep m = skip false cs col ∧
      (∀ c ∈ m.chars.head?, c ≠ ' ' ∧ c ≠ '\t') ∧
      m.col = col + (cs.length - m.chars.length) ∧ m.chars.length ≤ cs.length := by
  induction cs generalizing col with
  | nil => exact ⟨⟨[],col⟩,.nil _,rfl,by simp,rfl,Nat.le_refl _⟩
  | cons c rest ih =>
    by_cases h : c = ' ' ∨ c = '\t'
    · obtain ⟨m,hw,he,hn,hcol,hlen⟩ := ih (col+1)
      have hstep : SSWhite ⟨c::rest,col⟩ ⟨rest,col+1⟩ := by
        rcases h with rfl | rfl
        · exact .space _ _
        · exact .tab _ _
      exact ⟨m,.cons _ _ _ hstep hw,by simpa [skip,h] using he,hn,by simp;omega,by simp;omega⟩
    · refine ⟨⟨c::rest,col⟩,.nil _,rfl,?_,by simp,Nat.le_refl _⟩
      intro d hd
      have he : c=d := by simpa using hd
      subst d
      exact ⟨fun he => h (.inl he),fun he => h (.inr he)⟩

lemma whites_at_colzero {a b : SurfPos} (h : GStar SSWhite a b) (hz : a.col = 0) :
    SSeparateInLine a b := by
  cases h with
  | nil => exact SSeparateInLine.startOfLine_of_col0 hz
  | cons a m b h1 h2 => exact .whites _ _ (.mk _ _ _ h1 h2)

/-- At a line start, greedy skipping to later content at column zero
really is a sequence of YAML comment lines (not merely a string test). -/
lemma skip_lines (cs : List Char) (ok : Good cs)
    (hz : (skip false cs 0).col = 0)
    (hn : (skip false cs 0).chars ≠ []) :
    GStar SLComment ⟨cs,0⟩ (skip false cs 0) := by
  generalize hlen0 : cs.length = n
  induction n using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    obtain ⟨m,hw,he,hnot,hcol,hlen⟩ := split_white cs 0
    have hsep := whites_at_colzero hw rfl
    obtain ⟨ls,mc⟩ := m
    cases ls with
    | nil => simp [skipSep,skip] at he; rw [←he] at hn; contradiction
    | cons c r =>
      have good : Good r := by
        obtain ⟨pre,hpre⟩ := L4YAML.Proofs.SurfaceSpan.gstar_suffix
          (fun _ _ => L4YAML.Proofs.SurfaceSpan.sswhite_suffix) hw
        change pre ++ (c::r) = cs at hpre
        intro d hd
        apply ok
        rw [← hpre]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
      have hnwhite := hnot c (by simp)
      by_cases hbreak : c = '\n' ∨ c = '\r'
      · have hb : SBComment ⟨c::r,mc⟩ ⟨r,0⟩ := by
          rcases hbreak with rfl | rfl
          · exact .break _ _ (.lf _ _)
          · exact .break _ _ (.cr _ _)
        have hline : SLComment ⟨cs,0⟩ ⟨r,0⟩ :=
          .mk _ _ _ _ hsep (.none _) hb
        have heq : skip false r 0 = skip false cs 0 := by
          simpa [skipSep,skip,hnwhite.1,hnwhite.2,hbreak] using he
        have hlen' : r.length < cs.length := by simp at hlen; omega
        rw [←heq]
        exact .cons _ _ _ hline (ih r.length (by omega) r good (by rwa [heq]) (by rwa [heq]) rfl)
      · by_cases hhash : c = '#'
        · subst c
          have heq : skip true r (mc+1) = skip false cs 0 := by simpa [skipSep,skip] using he
          have hn' : (skip true r (mc+1)).chars ≠ [] := by rwa [heq]
          obtain ⟨q,z,htext,hb,hzc,hzl,hze,gz⟩ := comment_to_break r (mc+1) good hn'
          have hline : SLComment ⟨cs,0⟩ z := .mk _ _ _ _ hsep (.some _ _ (.mk _ _ _ htext)) hb
          obtain ⟨zs,zcol⟩ := z
          simp only at hzc; subst zcol
          have hlen' : zs.length < cs.length := by simp at hlen hzl; omega
          have he' : skip false zs 0 = skip false cs 0 := hze.trans heq
          rw [←he']
          exact .cons _ _ _ hline (ih zs.length (by omega) zs gz (by rwa [he']) (by rwa [he']) rfl)
        · have heq : (⟨c::r,mc⟩ : SurfPos) = skip false cs 0 := by
            simpa [skipSep,skip,hnwhite.1,hnwhite.2,hbreak,hhash] using he
          have hmc : mc = 0 := by rw [←heq] at hz; exact hz
          have hlen_eq : cs.length = (c::r).length := by simp [hmc] at hcol hlen; change cs.length = r.length+1; omega
          have he' : cs = c::r := by
            obtain ⟨pre,hpre⟩ := L4YAML.Proofs.SurfaceSpan.gstar_suffix
              (fun _ _ => L4YAML.Proofs.SurfaceSpan.sswhite_suffix) hw
            change pre ++ (c::r) = cs at hpre
            rw [←hpre] at hlen_eq
            have h0 : pre.length = 0 := by simp at hlen_eq; rw [hlen_eq]; rfl
            have hnil : pre = [] := List.length_eq_zero_iff.mp h0
            simpa [hnil] using hpre.symm
          rw [←heq,hmc,←he']
          exact .nil _

#print axioms skip_lines

/-- Separator skipping stops at the forbidden control.
    Only the whitespace lemmas above are used by the owner proof. -/
theorem invalidComment :
    skip false ['#', Char.ofNat 1, '\n', 'x'] 0 = ⟨[Char.ofNat 1, '\n', 'x'],1⟩ ∧
    ¬ isCommentTextChar (Char.ofNat 1) := by
  refine ⟨rfl, ?_⟩
  unfold isCommentTextChar isNbChar isPrintableProp isLineBreakProp isLineFeedProp isCarriageReturnProp
  decide +kernel

#print axioms invalidComment
end L4YAML.Tests.Guards.SkipLineSound
