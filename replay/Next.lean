import Proof
namespace L4YAML.FlowValueReplay
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TokenEvents L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
lemma atEnd {s k} (h : SSLComments ⟨[], k⟩ s) : s.chars = [] := by
  have hs := sslComments_suffix h
  simpa using hs
lemma noSep {s k} (h : SSeparateLines 1 ⟨[], k+1⟩ s) : False := by
  cases h
  · rename_i a hc hp
    rcases a with ⟨xs,j⟩
    have he : xs = [] := atEnd hc
    subst xs
    cases hp; (invOnly SIndent)
  · white
lemma endNode {s k e} (h : TBlockNode 1 .blockOut ⟨[], k+1⟩ s e) : s.chars = [] ∧ e = [] := by
  cases h <;> first
    | exact (noSep (by assumption)).elim
    | exact ⟨atEnd (by assumption), rfl⟩
    | (invOnly TOpt)
  all_goals try (invOnly TSeq); (invOnly Lift); exact (noSep (by assumption)).elim
  all_goals
    rename_i m a ev _ hc
    rcases a with ⟨xs,j⟩
    have he : xs = [] := atEnd hc
    subst xs
    try simp only [seqSpaces,Nat.reduceSub,Nat.zero_add,Nat.add_comm 1] at *
    (invOnly TBlockSeqEntries TBlockMapEntries) <;> (invOnly SIndent)
    all_goals (invOnly GLit)
lemma tailColon {cs : List Char} (h : (':'::cs) <:+ ['[','*','x',']',':']) : cs = [] := by
  obtain ⟨pre,h⟩ := h
  cases pre <;> simp at h
  repeat' (rename_i a t; cases t <;> simp at h)
  all_goals simp_all
-- A plain key has already consumed the first colon. The only remaining colon is final.
lemma key2 {s e} (h : TImplicitKey p2 s e) :
    e = [] ∧ s.chars <:+ ['[','*','x',']',':'] := by
  have aux : ∀ {a b}, SNsPlainOneLine .blockKey p2 a → GOpt SSeparateInLine a b →
      b.chars <:+ ['[','*','x',']',':'] := by
    intro a b pl sep
    have hab : b.chars <:+ a.chars := by
      cases sep
      · exact List.suffix_refl _
      · exact sSeparateInLine_suffix (by assumption)
    cases pl
    rename_i hf hg
    have hs := hab.trans (gstar_suffix (fun _ _ => snbNsPlainInLineEntry_suffix) hg)
    cases hf
    · exact absurd (‹¬isIndicatorProp _›) (by unfold isIndicatorProp; decide)
    · exact hs
  cases h
  · rename_i sep f
    obtain ⟨rfl,pl⟩ := f2 f
    exact ⟨rfl, aux pl sep⟩
  · exact ⟨rfl, aux (by assumption) (by assumption)⟩
lemma ent2 {s e} (h : TBlockMapEntry 0 p2 s e) : s.chars = [] ∧ e = [] := by
  cases h with
  | implicitKeyNode _ _ _ _ _ _ _ hk hc hn =>
    obtain ⟨rfl,hs⟩ := key2 hk
    cases hc
    have ht := tailColon hs
    subst_vars
    exact endNode hn
  | implicitKeyEmpty _ _ _ _ _ _ hk hc hn =>
    obtain ⟨rfl,hs⟩ := key2 hk
    cases hc
    have ht := tailColon hs
    subst_vars
    exact ⟨atEnd hn,rfl⟩
  | emptyKeyNode _ _ _ _ _ hc hn => cases hc; exact (node3 hn).elim
  | emptyKeyEmpty _ _ _ _ hc hn => cases hc; white
  | explicit _ _ _ _ _ _ _ _ _ hq _ _ _ _ _ _ => cases hq
  | explicitEmpty _ _ _ _ _ hq _ _ => cases hq
lemma emptyMap {k s e} (h : TBlockMapEntries 0 ⟨[],k⟩ s e) : False := by
  cases h <;> (invOnly SIndent) <;> (invOnly TBlockMapEntry) <;>
    first | (invOnly TImplicitKey) <;> leaf | repeat (invOnly GLit)
  all_goals (invOnly SNsPlain); (invOnly SNsPlainFirst)
lemma entries2 {s e} (h : TBlockMapEntries 0 p2 s e) : s.chars = [] ∧ e = [] := by
  cases h with
  | single _ _ _ _ _ hi he => cases hi; exact ent2 he
  | cons _ _ _ a _ _ _ hi he _ hm =>
    cases hi
    rcases a with ⟨xs,k⟩
    have hx : xs = [] := (ent2 he).1
    subst xs; exact (emptyMap hm).elim
-- Possible endpoints before whole-stream consumption is required.
inductive Stop : SurfPos → Prop where
  | first : Stop p0
  | second : Stop p2
  | last (k : Nat) : Stop ⟨[],k⟩
lemma entries0 {s e n} (h : TBlockMapEntries n p0 s e) : Stop s ∧ e = [] := by
  cases h with
  | single _ _ _ _ _ hi he =>
    cases hi; obtain ⟨rfl,rfl⟩ := ent0 he; exact ⟨.second,rfl⟩
  | cons _ _ _ _ _ _ _ hi he _ hm =>
    cases hi
    obtain ⟨rfl,rfl⟩ := ent0 he
    rcases s with ⟨xs,k⟩
    obtain ⟨hx,rfl⟩ := entries2 hm
    change xs = [] at hx
    subst xs; exact ⟨.last _,rfl⟩
lemma root {s e} (h : TBlockNode 0 .blockIn p0 s e) : Stop s ∧ e = [] := by
  cases h with
  | emptyNode _ _ _ _ hc => rw [c0 hc]; exact ⟨.first,rfl⟩
  | flowInBlock _ _ _ _ _ _ _ hs _ hf _ => cases sep0 hs; exact (f0 hf).elim
  | blockMap _ _ _ _ _ _ _ _ _ hp hc hm =>
    cases hp
    · cases c0 hc; exact entries0 hm
    · (invOnly TSeq); (invOnly Lift)
      have hh := sep0 (by assumption)
      subst_vars; leaf
  | blockSeq _ _ _ _ _ _ _ _ _ hp hc hm =>
    cases hp
    · cases c0 hc; simp only [seqSpaces,Nat.zero_add] at hm; cases hm <;> (invOnly SIndent) <;> (invOnly GLit)
    · (invOnly TSeq); (invOnly Lift)
      have hh := sep0 (by assumption)
      subst_vars; leaf
  | _ =>
    have hh := sep0 (by assumption)
    subst_vars; (invOnly TOpt) <;> first | (invOnly TSeq); leaf | (invOnly SCLLiteral SCLFolded)
lemma Stop.comments {a b} (ha : Stop a) (h : GStar SLComment a b) : Stop b := by
  cases ha with
  | first => have he : b = p0 := by white
             rw [he]; exact .first
  | second => have he : b = p2 := by white
              rw [he]; exact .second
  | last k =>
    rcases b with ⟨xs,j⟩
    have he := gstar_suffix (fun _ _ => slComment_suffix) h
    have hx : xs = [] := by simpa using he
    subst xs; exact .last _
lemma Stop.suf {a b e} (ha : Stop a) (h : TLDocumentSuffix a b e) : False := by
  cases ha <;> cases h <;> (invOnly SCDocumentEnd)
lemma Stop.sufs {a b e} (ha : Stop a) (h : TStar TLDocumentSuffix a b e) : Stop b ∧ e = [] := by
  cases h
  · exact ⟨ha,rfl⟩
  · exact (ha.suf (by assumption)).elim
lemma noDirective {s e} (h : TLDirectiveRun p0 s e) : False := by
  cases h
  · (invOnly TPlus); (invOnly TLOtherDirective); (invOnly TLDirective); (invOnly SLDirective)
  · (invOnly TStar) <;> (invOnly TLOtherDirective TLYamlDirective) <;> (invOnly TLDirective) <;> (invOnly SLDirective)
lemma doc {s e} (h : TOpt TLAnyDocument p0 s e) : Stop s ∧ e = [] := by
  cases h
  · exact ⟨.first,rfl⟩
  · (invOnly TLAnyDocument)
    · (invOnly TLDirectiveDocument); exact (noDirective (by assumption)).elim
    · (invOnly TLExplicitDocument); (invOnly SCDirectivesEnd)
    · (invOnly TLBareDocument); exact root (by assumption)
-- Induction also covers arbitrarily many empty implicit continuations.
lemma stream {a s e} (h : TLYamlStream a s e) (ha : a = p0) : Stop s ∧ e = [] := by
  induction h with
  | single a b c d e f hp hd hs =>
    subst a
    have hb : b = p0 := by cases hp; white
    subst b
    obtain ⟨hc,rfl⟩ := doc hd
    obtain ⟨h',rfl⟩ := hc.sufs hs
    exact ⟨h',rfl⟩
  | suffixContinue _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ ih =>
    obtain ⟨hc,_⟩ := ih ha
    cases hp; exact (hc.suf (by assumption)).elim
  | implicitContinue _ _ _ _ _ _ _ _ _ hc hd hs ih =>
    obtain ⟨hb,rfl⟩ := ih ha
    have he := hb.comments hc
    cases hd
    · obtain ⟨h',rfl⟩ := he.sufs hs
      exact ⟨h',rfl⟩
    · cases he <;> (invOnly TLExplicitDocument) <;> (invOnly SCDirectivesEnd)
lemma unique (e) (h : TraceOf "?\n:[*x]:" e) : e = [] := by
  obtain ⟨_,hs⟩ := h
  exact (stream hs rfl).2
lemma wellFormed : TraceWellFormed "?\n:[*x]:" := by
  intro e he
  rw [unique e he]
  exact (checkFrom_correct _ _).1 (by decide)
lemma iff_given (ha : ∃ docs, parseYaml "?\n:[*x]:" = .ok docs) :
    (∃ docs, parseYaml "?\n:[*x]:" = .ok docs) ↔
    (∃ e, TraceOf "?\n:[*x]:" e) ∧ TraceWellFormed "?\n:[*x]:" :=
  ⟨fun _ => ⟨⟨_,positive⟩,wellFormed⟩, fun _ => ha⟩
lemma repaired :
    (∃ docs, parseYaml "?\n:[*x]:" = .ok docs) ↔
    (∃ e, TraceOf "?\n:[*x]:" e) ∧ TraceWellFormed "?\n:[*x]:" := by
  apply iff_given
  have h : (match parseYaml "?\n:[*x]:" with | .ok _ => true | _ => false) = true := by native_decide
  split at h
  · exact ⟨_,by assumption⟩
  · contradiction
#print axioms unique
#print axioms wellFormed
#print axioms iff_given
#print axioms repaired
end L4YAML.FlowValueReplay
