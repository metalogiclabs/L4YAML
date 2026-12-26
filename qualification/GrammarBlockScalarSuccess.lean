import GrammarZeroStructural
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarAtomicCut
open L4YAML.Tests.Guards.GrammarZeroBody L4YAML.Tests.Guards.GrammarZeroStructural
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart
open L4YAML.Tests.Guards.GrammarOwnedUntil L4YAML.Tests.Guards.GrammarOwnedQuoteUntil
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Need)
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBlockScalarSuccess

def ScalarHeader (c : Char) := c='|' ∨ c='>'

lemma scalar_shape {q r : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Significant q r a b u v ps rs) (hbyte : q.chars.head?=some c)
    (hc : ScalarHeader c) (hstrict : SelectedProgress q r) :
    a=b ∧ ps=rs ∧ v=.mid ∧ ∃ n P, BlockScalarEnd P n q r := by
  cases h with
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ =>
    cases h; simp at hbyte; subst c; simp [ScalarHeader] at hc
  | neutral h hn hp hsig hout =>
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact (hsig rfl).elim
    | docPrefix h =>
      cases h with
      | comments _ _ hg =>
        have hq : skipSep q=q := by
          obtain ⟨cs,col⟩ := q
          cases cs with
          | nil => simp at hbyte
          | cons x xs => simp at hbyte; subst x; rcases hc with rfl|rfl <;> rfl
        have hs := gstar_slComment_skip hg
        rw [hq] at hs
        have hh := (skip_suffix false r.chars r.col).length_le
        change (skipSep r).chars.length ≤ r.chars.length at hh
        rw [←hs] at hh
        unfold SelectedProgress at hstrict
        omega
      | bom _ _ _ hg => simp at hbyte; subst c; simp [ScalarHeader] at hc
    | literal h hh | folded h hh =>
      cases hp; exact ⟨rfl,rfl,rfl,_,_,hh⟩
    | directive h => cases h <;> simp at hbyte <;> subst c <;> simp [ScalarHeader] at hc
    | docStart h | docEnd h => cases h <;> simp at hbyte <;> subst c <;> simp [ScalarHeader] at hc
    | plain h _ _ =>
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf with
      | nonIndicator ch rest col _ hi =>
        simp at hbyte; subst ch; rcases hc with rfl|rfl <;> exact (hi (by decide)).elim
      | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => simp at hbyte; subst c; simp [ScalarHeader] at hc
    | quotedSingle h _ _ | quotedDouble h _ =>
      cases h with | mk _ _ _ hl _ _ => cases hl; simp at hbyte; subst c; simp [ScalarHeader] at hc
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hbyte; subst c; simp [ScalarHeader] at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hbyte; subst c; simp [ScalarHeader] at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hbyte; subst c; simp [ScalarHeader] at hc
    | dash h | question h _ | colon h _ | gluedColon h | comma h => cases h; simp at hbyte; subst c; simp [ScalarHeader] at hc

/-- For scalar replay the consequential distinction is not all block history,
nor even the exact numeric floor: it is the source stop computed at the
native minimum. A different floor is harmless only when this stop agrees. -/
def FloorStopReceipt (p : ScannerState) (q r : SurfPos) : Prop :=
  ∃ m, blockScalarStop (max 0 ((adOf p).currentIndent+1)).toNat q=some m ∧ skipSep m=skipSep r

lemma receipt_from_source_floor {p : ScannerState} {q r : SurfPos} {n : Nat} {P : SurfPos → SurfPos → Prop}
    (h : BlockScalarEnd P n q r) (hmin : n=(max 0 ((adOf p).currentIndent+1)).toNat) :
    FloorStopReceipt p q r := by
  obtain ⟨m,hstop,_,hc⟩ := h
  exact ⟨m,by rwa [←hmin],sslComments_skip hc⟩

theorem preserve_scalar_at_receipt {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hd : scanNextToken_dispatchContent (adOf p) c=.ok t)
    (src : UntilSourceStep i s p c e) (hstrict : SelectedProgress src.landing src.finish)
    (hc : ScalarHeader c) (hstop : FloorStopReceipt p src.landing src.finish) :
    OwnedUntil i t e := by
  obtain ⟨hstk,hphase,hrole,_⟩ := scalar_shape src.fragment src.byte hc hstrict
  obtain ⟨m,hm,hskip⟩ := hstop
  obtain ⟨rr,hcr⟩ := corr_of_prefix (.step path hs)
  have hcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update src.corr
  have hpk : (adOf p).peek?=some c := by rw [adOf_peek]; exact preprocess_peek_eq s p c hp
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp (bundle_of_prefix path).base
  have hb' : L4YAML.Proofs.IndentStackBase.SentinelBase (adOf p) := by
    unfold adOf; split <;> exact hb
  have hlo := currentIndent_ge_of_base hb' hcorr
  have he := dispatchContent_blockScalar_at hcorr hcr hpk hc hlo hd
  rw [hm] at he
  cases he
  have hzt : t.flowLevel=0 := by
    rw [dispatchContent_preserves_flowLevel _ _ _ hd,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp]
    exact hz
  have he' : skipSep src.finish=skipSep (surf i t) := by
    rw [surf_of_corr (prefix_input (.step path hs)) hcr]; exact hskip.symm
  exact preserve_block_neutral path hz hp src hs hstk hphase hrole hzt he'

def ScalarOwnerResidual : Prop :=
  ∀ i s p t c b e z, Member i → ScanPrefix i s → BodyActive i s b e z → s.flowLevel=0 →
    scanNextToken_preprocess s=.ok (some (p,c)) → ScalarHeader c →
    scanNextToken_dispatchContent (adOf p) c=.ok t → scanNextToken s=.ok (some t) →
    ∀ src : UntilSourceStep i s p c e, SelectedProgress src.landing src.finish →
      FloorStopReceipt p src.landing src.finish

def PlainResidual : Prop :=
  ∀ i s p t c b e z, Member i → ScanPrefix i s → BodyActive i s b e z → s.flowLevel=0 →
    scanNextToken_preprocess s=.ok (some (p,c)) →
    ¬ QuoteChar c → c≠'&' → c≠'*' → c≠'!' → ¬ ScalarHeader c →
    scanNextToken_dispatchContent (adOf p) c=.ok t →
    scanNextToken s=.ok (some t) → OwnedUntil i t e

theorem scalar_from_owner_and_plain (Howner : ScalarOwnerResidual) (Hp : PlainResidual) : ScalarResidual := by
  intro i s p t c b e z hm path ha hz hp hq har hal htag hd hs
  by_cases hc : ScalarHeader c
  · have hh : c≠'#' := by rcases hc with rfl|rfl <;> decide
    obtain ⟨src,hstrict⟩ := owned_source_step_before_end_block path ha.cut ha.before hp hh
    exact preserve_scalar_at_receipt path hz hp hs hd src hstrict hc
      (Howner i s p t c b e z hm path ha hz hp hc hd hs src hstrict)
  · exact Hp i s p t c b e z hm path ha hz hp hq har hal htag hc hd hs

theorem leaf33_from_owner_and_plain (Howner : ScalarOwnerResidual) (Hp : PlainResidual) :
    L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  leaf33_from_block_scalars (scalar_from_owner_and_plain Howner Hp)

#print axioms preserve_scalar_at_receipt
#print axioms leaf33_from_owner_and_plain
end L4YAML.Tests.Guards.GrammarBlockScalarSuccess
