import OwedAliasMapRead
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedAliasMapRead
namespace L4YAML.Tests.Guards.OwedAliasSeqRead

lemma span_no_break {a z : SurfPos} {c : Char} {r : List Char}
    (h : KeyOneLine a z) (hc : L4YAML.CharPredicates.isLineBreakBool c = true)
    (ha : c::r <:+ a.chars) (hz : z.chars <:+ r) : False := by
  obtain ⟨P,hP⟩ := ha
  obtain ⟨R,hR⟩ := hz
  have ht : a.chars = (P ++ c::R) ++ z.chars := by rw [←hP,←hR]; simp
  unfold KeyOneLine at h
  rw [ht,List.length_append,show (P ++ c::R).length + z.chars.length - z.chars.length = (P ++ c::R).length by omega] at h
  rw [List.take_append_of_le_length (by omega : (P ++ c::R).length ≤ (P ++ c::R).length),List.take_length] at h
  have hmem : c ∈ P ++ c::R := by simp
  have hbad := List.all_eq_true.mp h c hmem
  rw [hc] at hbad; cases hbad

lemma break_no_key {a z u v : SurfPos} (h : KeyOneLine a z)
    (hu : u.chars <:+ a.chars) (hv : z.chars <:+ v.chars)
    (hb : SBBreak u v) : False := by
  cases hb with
  | crLf r col => exact span_no_break h (c:='\r') rfl hu (hv.trans (List.suffix_cons '\n' _))
  | cr r col => exact span_no_break h (c:='\r') rfl hu hv
  | lf r col => exact span_no_break h (c:='\n') rfl hu hv

lemma key_no_comment_break {a z b m : SurfPos}
    (hk : KeyOneLine a z) (ha : b.chars <:+ a.chars) (hz : z.chars <:+ m.chars)
    (hn : z.chars ≠ []) (hcol : 0 < b.col)
    (hc : SSLComments b m) : False := by
  cases hc with
  | startOfLine chars _ _ => simp at hcol
  | withComment _ x _ hb hs =>
    have hzx := hz.trans (gstar_suffix (fun _ _ => slComment_suffix) hs)
    cases hb with
    | noSep _ hb =>
      cases hb with
      | eof _ => have := hzx.length_le; simp at this; exact hn this
      | «break» => rename_i hbreak; exact break_no_key hk ha hzx hbreak
    | withSep b₁ b₂ _ hsep ht hb =>
      have hb2 := (gopt_suffix (fun _ _ => scNbCommentText_suffix) ht).trans ((sSeparateInLine_suffix hsep).trans ha)
      cases hb with
      | eof _ => have := hzx.length_le; simp at this; exact hn this
      | «break» => rename_i hbreak; exact break_no_key hk hb2 hzx hbreak

lemma alias_end_positive {a b : SurfPos} (h : SCNsAliasNode a b) : 0 < b.col := by
  cases h; rename_i h _
  have he := L4YAML.Proofs.StreamAccum.gplus_gchar_col_lt h
  simp at he; omega

lemma alias_key_sep_inline {n : Nat} {c : YamlContext} {a b z d : SurfPos}
    (ha : SCNsAliasNode a b) (hk : KeyOneLine a z)
    (hsep : GOpt (SSeparate n c) b z) (hcolon : GLit ':' z d) :
    GOpt SSeparateInLine b z := by
  cases hsep with
  | none => exact .none _
  | some _ hs =>
    have hn : z.chars ≠ [] := by cases hcolon; simp
    have hpos := alias_end_positive ha
    have hsub := scNsAliasNode_suffix ha
    cases c <;> try exact .some _ _ hs
    all_goals
      cases hs with
      | inline _ h => exact .some _ _ h
      | commented _ _ hc hp =>
        exact (key_no_comment_break hk hsub (sFlowLinePrefix_suffix hp) hn hpos hc).elim

lemma seq_alias_entry {n : Nat} {c : YamlContext} {i : String} {q : ScannerState}
    {a a' b : SurfPos} {e : List Event} {name : String}
    (hn : (realToks q).head?.map (·.val) = some (.alias name))
    (hk : keyOk q = true) (hs : a.chars.head? = some '*') (hal : SCNsAliasNode a a')
    (h : TFlowSeqEntry n c a b e) : ∃ e', (FlowEntry n c i q true).1 a' b e' := by
  have hjson : jsonLast i q = false := by
    unfold jsonLast
    cases ht : (realToks q).head? with
    | none => simp [ht] at hn
    | some t =>
      rw [ht] at hn; simp only [Option.map_some,Option.some.injEq] at hn; simp [hn]
  have hempty {a : SurfPos} : (FlowEntry n c i q true).1 a a [] := by
    simp only [FlowEntry,hn,finished,↓reduceIte]
    exact .left _ _ _ ⟨rfl,rfl⟩
  have hpair {u d z : SurfPos} {ev : List Event}
      (hsep : GOpt (SSeparate n c) a' u) (hkey : KeyOneLine a u) (hc : GLit ':' u d)
      (hval : OptT (TSeq (Lift (SSeparate n c)) (TFlowNode n c)) d z ev) :
      (FlowEntry n c i q true).1 a' z ev := by
    simp only [FlowEntry,hn,finished,↓reduceIte,hjson,Bool.true_and]
    by_cases hE : flowExplicitOpen i q = true
    · simp only [hE,Bool.not_true,↓reduceIte]
      exact .right _ _ _ (.mk _ _ _ [] _ ⟨hsep,rfl⟩ (.mk _ _ _ [] _ ⟨hc,rfl⟩ hval))
    · have hE' : flowExplicitOpen i q = false := by simpa using hE
      simp only [hE',Bool.not_false,↓reduceIte]
      exact .right _ _ _ ⟨hk,.mk _ _ _ [] _ ⟨⟨_,alias_key_sep_inline hal hkey hsep hc,hc⟩,rfl⟩ hval⟩
  cases h
  case node =>
    have he := alias_det hal (alias_of_node (by assumption : TFlowNode n c a _ _) hs)
    subst he; exact ⟨[],hempty⟩
  case pairValue =>
    have ha' := alias_of_node (by assumption : TFlowNode n c a _ _) hs
    have he := alias_det hal ha'
    subst he
    exact ⟨_,hpair (by assumption) (by assumption) (by assumption)
      (.right _ _ _ (.mk _ _ _ [] _ ⟨by assumption,rfl⟩ (by assumption)))⟩
  case pairEmpty =>
    have ha' := alias_of_node (by assumption : TFlowNode n c a _ _) hs
    have he := alias_det hal ha'
    subst he
    exact ⟨[],hpair (by assumption) (by assumption) (by assumption) (.left _ _ _ ⟨rfl,rfl⟩)⟩
  case pairJsonAdjacentValue =>
    exact (json_not_star (by assumption : TCFlowJsonNode n c a _ _) hs).elim
  all_goals
    have hQ {u : SurfPos} (h : GLit '?' a u) : False := by cases h; simp at hs
    have hC {u : SurfPos} (h : GLit ':' a u) : False := by cases h; simp at hs
    exfalso
    first | apply hQ; assumption | apply hC; assumption

#print axioms alias_key_sep_inline
#print axioms seq_alias_entry
end L4YAML.Tests.Guards.OwedAliasSeqRead
