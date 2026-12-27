import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc
import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock
import L4YAML.Proofs.Production.PreprocessProduction
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
namespace L4YAML.Tests.Guards.GrammarFlowLayout

/-- All atomic flow lexemes and separators transmit a lower bound on
the physical column. The bound belongs to the *source* outer layout,
not to a scanner state reconstructed from a successful transition. -/
lemma lit_ge {n : Nat} {ch : Char} {s m : SurfPos} (h : GLit ch s m) (hs : n ≤ s.col) : n ≤ m.col := by
  cases h; simp at hs ⊢; omega

lemma dq_one_ge {n : Nat} {s m : SurfPos} (h : SNbDoubleOneLine s m) (hs : n ≤ s.col) : n ≤ m.col := by
  induction h with
  | nil => exact hs
  | cons _ _ _ hch _ ih => apply ih; cases hch <;> simp_all <;> omega

lemma sq_one_ge {n : Nat} {s m : SurfPos} (h : SNbSingleOneLine s m) (hs : n ≤ s.col) : n ≤ m.col := by
  induction h with
  | nil => exact hs
  | cons _ _ _ hch _ ih => apply ih; cases hch <;> simp_all <;> omega

lemma dq_break_ge {n : Nat} {s m : SurfPos} (h : SSDoubleBreak n s m) : n ≤ m.col := by
  cases h with
  | escaped _ h => cases h; exact flowLinePrefix_col ‹SFlowLinePrefix n _ m›
  | flowFold _ _ _ _ _ h => exact flowLinePrefix_col h

lemma dq_multi_ge {n : Nat} {s m : SurfPos} (h : SNbDoubleMultiLine n s m) (hs : n ≤ s.col) : n ≤ m.col := by
  induction h with
  | single _ _ h => exact dq_one_ge h hs
  | multi _ _ _ _ _ _ hbreak _ ih => exact ih (dq_break_ge hbreak)

lemma sq_multi_ge {n : Nat} {s m : SurfPos} (h : SNbSingleMultiLine n s m) (hs : n ≤ s.col) : n ≤ m.col := by
  induction h with
  | single _ _ h => exact sq_one_ge h hs
  | multi _ _ _ _ _ _ _ _ _ hp _ ih => exact ih (flowLinePrefix_col hp)

lemma dq_ge {n : Nat} {c : YamlContext} {s m : SurfPos} (h : SCDoubleQuoted n c s m) (hs : n ≤ s.col) : n ≤ m.col := by
  cases h with
  | mk _ _ _ hl ht hr =>
    apply lit_ge hr
    have hs' := lit_ge hl hs
    cases c <;> first | exact dq_multi_ge ht hs' | exact dq_one_ge ht hs'

lemma sq_ge {n : Nat} {c : YamlContext} {s m : SurfPos} (h : SCSingleQuoted n c s m) (hs : n ≤ s.col) : n ≤ m.col := by
  cases h with
  | mk _ _ _ hl ht hr =>
    apply lit_ge hr
    have hs' := lit_ge hl hs
    cases c <;> first | exact sq_multi_ge ht hs' | exact sq_one_ge ht hs'

lemma plain_ge {n : Nat} {c : YamlContext} {s m : SurfPos} (h : SNsPlain n c s m) (hs : n ≤ s.col) : n ≤ m.col := by
  obtain ⟨a,hfirst,hsteps⟩ := plain_steps h
  apply steps_ge hsteps
  cases hfirst <;> simp_all <;> omega

lemma alias_ge {n : Nat} {s m : SurfPos} (h : SCNsAliasNode s m) (hs : n ≤ s.col) : n ≤ m.col := by
  cases h
  rename_i hplus hstop
  cases hplus
  rename_i hchar hrest
  have hh := gchar_run_col hrest
  cases hchar
  simp_all
  omega

/-- An actual source path in a *single flow span*: each atom is either a
grammar separator or one exact original significant lexical production.
This is not a parser approximation: the construction below consumes the
original mutually recursive event-annotated derivations. -/
inductive Edge (n : Nat) : SurfPos → SurfPos → Prop where
  | sep {c s m} : SSeparate n c s m → Edge n s m
  | lit {c s m} : GLit c s m → (c='[' ∨ c=']' ∨ c='{' ∨ c='}' ∨ c=',' ∨ c='?' ∨ c=':') → Edge n s m
  | plain {c s m} : SNsPlain n c s m → Edge n s m
  | dq {c s m} : SCDoubleQuoted n c s m → Edge n s m
  | sq {c s m} : SCSingleQuoted n c s m → Edge n s m
  | tag {s m} : SCNsTagProperty s m → Edge n s m
  | anchor {s m} : SCNsAnchorProperty s m → Edge n s m
  | alias {s m} : SCNsAliasNode s m → Edge n s m

lemma Edge.ge {n : Nat} {s m : SurfPos} (h : Edge n s m) (hs : n ≤ s.col) : n ≤ m.col := by
  cases h with
  | sep h => exact sep_ge h hs
  | lit h _ => exact lit_ge h hs
  | plain h => exact plain_ge h hs
  | dq h => exact dq_ge h hs
  | sq h => exact sq_ge h hs
  | tag h => have := tag_col h; omega
  | anchor h => have := anchor_col h; omega
  | alias h => exact alias_ge h hs

def Path (n : Nat) (s m : SurfPos) := GStar (Edge n) s m

lemma path_end {n : Nat} {s m : SurfPos} (h : Path n s m) (hs : n ≤ s.col) : n ≤ m.col := by
  induction h with
  | nil => exact hs
  | cons _ _ _ h _ ih => exact ih (h.ge hs)

lemma atom {n : Nat} {s m : SurfPos} (h : Edge n s m) : Path n s m := .cons _ _ _ h (.nil _)

lemma append {n : Nat} {s m f : SurfPos} (h : Path n s m) (h' : Path n m f) : Path n s f := by
  induction h with
  | nil => exact h'
  | cons _ _ _ he _ ih => exact .cons _ _ _ he (ih h')

lemma optSep {n : Nat} {c : YamlContext} {s m : SurfPos} (h : GOpt (SSeparate n c) s m) : Path n s m := by
  cases h with
  | none => exact .nil _
  | some _ h => exact atom (.sep h)

lemma props {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (h : TCNsProperties n c s m ev) :
    Path n s m := by
  cases h with
  | tagFirst _ _ _ _ _ ht hs =>
    cases hs with
    | none => exact atom (.tag ht.1)
    | some _ _ _ h =>
      cases h with
      | mk _ _ _ _ _ hsep ha => exact append (atom (.tag ht.1)) (append (atom (.sep hsep.1)) (atom (.anchor ha.1)))
  | anchorFirst _ _ _ _ _ ha hs =>
    cases hs with
    | none => exact atom (.anchor ha.1)
    | some _ _ _ h =>
      cases h with
      | mk _ _ _ _ _ hsep ht => exact append (atom (.anchor ha.1)) (append (atom (.sep hsep.1)) (atom (.tag ht.1)))



mutual
lemma tFlowNodePath {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowNode n c s m ev → Path n s m
  | .alias _ _ _ _ _ h0 => atom (.alias h0.1)
  | .content _ _ _ _ _ h0 => tFlowContentPath h0
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3 => append (props h0) (append (atom (.sep h1)) (tFlowContentPath h3))
  | .propsEmpty _ _ _ _ _ h0 => props h0
lemma tFlowContentPath {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowContent n c s m ev → Path n s m
  | .plain _ _ _ _ h0 => atom (.plain h0)
  | .flowSeq _ _ _ _ _ h0 => tFlowSequencePath h0
  | .flowMap _ _ _ _ _ h0 => tFlowMappingPath h0
  | .singleQ _ _ _ _ h0 => atom (.sq h0)
  | .doubleQ _ _ _ _ h0 => atom (.dq h0)
lemma tCFlowJsonContentPath {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonContent n c s m ev → Path n s m
  | .flowSeq _ _ _ _ _ h0 => tFlowSequencePath h0
  | .flowMap _ _ _ _ _ h0 => tFlowMappingPath h0
  | .singleQ _ _ _ _ h0 => atom (.sq h0)
  | .doubleQ _ _ _ _ h0 => atom (.dq h0)
lemma tCFlowJsonNodePath {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonNode n c s m ev → Path n s m
  | .content _ _ _ _ _ h0 => tCFlowJsonContentPath h0
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2 => append (props h0) (append (atom (.sep h1)) (tCFlowJsonContentPath h2))
lemma tFlowSequencePath {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSequence n c s m ev → Path n s m
  | .empty _ _ _ _ _ _ h0 h1 h2 => append (atom (.lit h0 (by decide))) (append (optSep h1) (atom (.lit h2 (by decide))))
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 => append (atom (.lit h0 (by decide))) (append (optSep h1) (append (tFlowSeqEntriesPath h2) (atom (.lit h3 (by decide)))))
lemma tFlowSeqEntriesPath {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSeqEntries n c s m ev → Path n s m
  | .single _ _ _ _ _ _ h0 h1 => append (tFlowSeqEntryPath h0) (optSep h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => append (tFlowSeqEntryPath h0) (append (optSep h1) (append (atom (.lit h2 (by decide))) (append (optSep h3) (tFlowSeqEntriesPath h4))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 => append (tFlowSeqEntryPath h0) (append (optSep h1) (append (atom (.lit h2 (by decide))) (optSep h3)))
lemma tFlowSeqEntryPath {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSeqEntry n c s m ev → Path n s m
  | .node _ _ _ _ _ h0 => tFlowNodePath h0
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ _ h3 h4 h5 => append (tFlowNodePath h0) (append (optSep h1) (append (atom (.lit h3 (by decide))) (append (atom (.sep h4)) (tFlowNodePath h5))))
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 _ _ h3 => append (tFlowNodePath h0) (append (optSep h1) (atom (.lit h3 (by decide))))
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ _ h3 h4 h5 => append (tCFlowJsonNodePath h0) (append (optSep h1) (append (atom (.lit h3 (by decide))) (append (optSep h4) (tFlowNodePath h5))))
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (append (tCFlowJsonNodePath h2) (append (optSep h3) (append (atom (.lit h4 (by decide))) (append (optSep h5) (tFlowNodePath h6))))))
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (append (tFlowNodePath h2) (append (optSep h3) (append (atom (.lit h4 (by decide))) (append (atom (.sep h5)) (tFlowNodePath h6))))))
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (append (tFlowNodePath h2) (append (optSep h3) (atom (.lit h4 (by decide))))))
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (tFlowNodePath h2))
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1 => append (atom (.lit h0 (by decide))) (atom (.sep h1))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (tFlowNodePath h2))
  | .emptyKeyEmpty _ _ _ _ h0 => atom (.lit h0 (by decide))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (append (atom (.lit h2 (by decide))) (append (atom (.sep h3)) (tFlowNodePath h4))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (atom (.lit h2 (by decide))))
lemma tFlowMappingPath {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapping n c s m ev → Path n s m
  | .empty _ _ _ _ _ _ h0 h1 h2 => append (atom (.lit h0 (by decide))) (append (optSep h1) (atom (.lit h2 (by decide))))
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 => append (atom (.lit h0 (by decide))) (append (optSep h1) (append (tFlowMapEntriesPath h2) (atom (.lit h3 (by decide)))))
lemma tFlowMapEntriesPath {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapEntries n c s m ev → Path n s m
  | .single _ _ _ _ _ _ h0 h1 => append (tFlowMapEntryPath h0) (optSep h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => append (tFlowMapEntryPath h0) (append (optSep h1) (append (atom (.lit h2 (by decide))) (append (optSep h3) (tFlowMapEntriesPath h4))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 => append (tFlowMapEntryPath h0) (append (optSep h1) (append (atom (.lit h2 (by decide))) (optSep h3)))
lemma tFlowMapEntryPath {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapEntry n c s m ev → Path n s m
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (append (tFlowNodePath h2) (append (optSep h3) (append (atom (.lit h4 (by decide))) (append (atom (.sep h5)) (tFlowNodePath h6))))))
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (append (tFlowNodePath h2) (append (optSep h3) (atom (.lit h4 (by decide))))))
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (tFlowNodePath h2))
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => append (tFlowNodePath h0) (append (optSep h1) (append (atom (.lit h2 (by decide))) (append (atom (.sep h3)) (tFlowNodePath h4))))
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2 => append (tFlowNodePath h0) (append (optSep h1) (atom (.lit h2 (by decide))))
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => append (tCFlowJsonNodePath h0) (append (optSep h1) (append (atom (.lit h2 (by decide))) (append (optSep h3) (tFlowNodePath h4))))
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (append (tCFlowJsonNodePath h2) (append (optSep h3) (append (atom (.lit h4 (by decide))) (append (optSep h5) (tFlowNodePath h6))))))
  | .bareKey _ _ _ _ _ h0 => tFlowNodePath h0
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (tFlowNodePath h2))
  | .emptyKeyEmpty _ _ _ _ h0 => atom (.lit h0 (by decide))
  | .explicitEmptyNodes _ _ _ _ _ h0 h1 => append (atom (.lit h0 (by decide))) (atom (.sep h1))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (append (atom (.lit h2 (by decide))) (append (atom (.sep h3)) (tFlowNodePath h4))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 => append (atom (.lit h0 (by decide))) (append (atom (.sep h1)) (atom (.lit h2 (by decide))))
end
/-- A separator has the same logical landing as its far end. Every
other original lexical edge starts on its own significant byte. -/
lemma Edge.start {n : Nat} {s m : SurfPos} (h : Edge n s m) :
    skipSep s=skipSep m ∨ skipSep s=s := by
  cases h with
  | sep h => exact .inl (sep_skip h)
  | lit h hc =>
    right; cases h; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [skipSep,skip]
  | plain h => exact .inr (skipSep_stop (contentHead_sepStop (plain_contentHead h)))
  | dq h => exact .inr (skipSep_stop (contentHead_sepStop (dq_contentHead h)))
  | sq h => exact .inr (skipSep_stop (contentHead_sepStop (sq_contentHead h)))
  | tag h => obtain ⟨_,_,rfl⟩ := tag_head h; exact .inr (by simp [skipSep,skip])
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; exact .inr (by simp [skipSep,skip])
  | alias h => obtain ⟨_,_,rfl⟩ := alias_head h; exact .inr (by simp [skipSep,skip])

/-- The complete remaining flow span gives the first actual lexical edge
with the source floor. This proof is independent of scanner success. -/
theorem path_next {n : Nat} {s f : SurfPos} (h : Path n s f) (hs : n ≤ s.col) :
    skipSep s=skipSep f ∨ ∃ r, n ≤ (skipSep s).col ∧ Edge n (skipSep s) r ∧ Path n r f := by
  induction h with
  | nil => exact .inl rfl
  | cons _ _ _ he _ ih =>
    rcases he.start with heq | heq
    · rw [heq]; exact ih (he.ge hs)
    · exact .inr ⟨_,heq.symm ▸ hs,heq.symm ▸ he,by assumption⟩

theorem flow_landing_ge {n : Nat} {s f : SurfPos} (h : Path n s f) (hs : n ≤ s.col)
    (hn : skipSep s ≠ skipSep f) : n ≤ (skipSep s).col := by
  rcases path_next h hs with hh | ⟨_,hg,_,_⟩
  · contradiction
  · exact hg

lemma Edge.suffix {n : Nat} {s m : SurfPos} (h : Edge n s m) : m.chars <:+ s.chars := by
  cases h with
  | sep h => exact sSeparate_suffix h
  | lit h _ => exact glit_suffix h
  | plain h => exact snsPlain_suffix h
  | dq h => exact scDoubleQuoted_suffix h
  | sq h => exact scSingleQuoted_suffix h
  | tag h => exact scNsTagProperty_suffix h
  | anchor h => exact scNsAnchorProperty_suffix h
  | alias h => exact scNsAliasNode_suffix h

lemma path_suffix {n : Nat} {s m : SurfPos} (h : Path n s m) : m.chars <:+ s.chars :=
  gstar_suffix (fun _ _ h => h.suffix) h

/-- A pending actual close remains ahead of any separator-stripped source
cut in its original flow span. -/
lemma path_before_close {n : Nat} {s z f : SurfPos} {ch : Char}
    (h : Path n s z) (hc : GLit ch z f) (hb : ch=']' ∨ ch='}') :
    skipSep s ≠ skipSep f := by
  have hs : (skipSep f).chars.length ≤ f.chars.length := (skip_suffix _ _ _).length_le
  have hz : skipSep z=z := by cases hc; rcases hb with rfl|rfl <;> simp [skipSep,skip]
  have hlt : f.chars.length < z.chars.length := by cases hc; simp
  have hh : z.chars.length ≤ (skipSep s).chars.length := by
    induction h with
    | nil => rw [hz]; exact Nat.le_refl _
    | cons _ _ _ he hr ih =>
      rcases he.start with heq|heq
      · rw [heq]; exact ih hc hz hlt
      · rw [heq]; exact Nat.le_trans (path_suffix hr).length_le he.suffix.length_le
  intro he; rw [he] at hh; omega

lemma sequence_open {n : Nat} {c : YamlContext} {s f : SurfPos} {ev : List Event}
    (h : TFlowSequence n c s f ev) :
    ∃ q z, GLit '[' s q ∧ Path n q z ∧ GLit ']' z f := by
  cases h with
  | empty => exact ⟨_,_,‹GLit _ _ _›,optSep ‹GOpt _ _ _›,‹GLit _ _ _›⟩
  | nonempty => exact ⟨_,_,‹GLit _ _ _›,append (optSep ‹GOpt _ _ _›) (tFlowSeqEntriesPath ‹TFlowSeqEntries _ _ _ _ _›),‹GLit _ _ _›⟩

lemma mapping_open {n : Nat} {c : YamlContext} {s f : SurfPos} {ev : List Event}
    (h : TFlowMapping n c s f ev) :
    ∃ q z, GLit '{' s q ∧ Path n q z ∧ GLit '}' z f := by
  cases h with
  | empty => exact ⟨_,_,‹GLit _ _ _›,optSep ‹GOpt _ _ _›,‹GLit _ _ _›⟩
  | nonempty => exact ⟨_,_,‹GLit _ _ _›,append (optSep ‹GOpt _ _ _›) (tFlowMapEntriesPath ‹TFlowMapEntries _ _ _ _ _›),‹GLit _ _ _›⟩

/-- Explicitly preserve *the key-context* distinction: the original inline
block-key production lifts to any floor, including the column just after
the opening bracket. This eliminates a false requirement that key-context
grammar with indentation parameter zero is physically at stream level. -/
lemma key_sequence_open {s f : SurfPos} {ev : List Event}
    (h : TFlowSequence 0 .blockKey s f ev) :
    ∃ q z, GLit '[' s q ∧ Path (s.col+1) q z ∧ GLit ']' z f := by
  exact sequence_open (embSequence (n':=s.col+1) .key h)

lemma key_mapping_open {s f : SurfPos} {ev : List Event}
    (h : TFlowMapping 0 .blockKey s f ev) :
    ∃ q z, GLit '{' s q ∧ Path (s.col+1) q z ∧ GLit '}' z f := by
  exact mapping_open (embMapping (n':=s.col+1) .key h)

/-- Actual separators retained from the original grammar, including their
context-specific indentation production. A naked hash is never promoted to
trivia merely because skipSep would erase it. -/
abbrev SepPath (n : Nat) := GStar (fun a b => ∃ c, SSeparate n c a b)

theorem path_next_with_sep {n : Nat} {s f : SurfPos} (h : Path n s f) (hs : n ≤ s.col) :
    (skipSep s=skipSep f ∧ SepPath n s f) ∨
      ∃ r, n≤(skipSep s).col ∧ SepPath n s (skipSep s) ∧ Edge n (skipSep s) r ∧ Path n r f := by
  induction h with
  | nil => exact .inl ⟨rfl,.nil _⟩
  | cons a b z he ht ih =>
    cases he with
    | sep h =>
      have heq := sep_skip h
      rcases ih (sep_ge h hs) with ⟨heq',hsep⟩ | ⟨r,hcol,hsep,he,hr⟩
      · exact .inl ⟨heq.trans heq',.cons _ _ _ ⟨_,h⟩ hsep⟩
      · rw [heq]; exact .inr ⟨r,hcol,.cons _ _ _ ⟨_,h⟩ hsep,he,hr⟩
    | lit h hl =>
      have hs' : skipSep a=a := by cases h; rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [skipSep,skip]
      rw [hs']; exact .inr ⟨_,hs,.nil _,.lit h hl,ht⟩
    | plain h =>
      rw [skipSep_stop (contentHead_sepStop (plain_contentHead h))]
      exact .inr ⟨_,hs,.nil _,.plain h,ht⟩
    | dq h =>
      rw [skipSep_stop (contentHead_sepStop (dq_contentHead h))]
      exact .inr ⟨_,hs,.nil _,.dq h,ht⟩
    | sq h =>
      rw [skipSep_stop (contentHead_sepStop (sq_contentHead h))]
      exact .inr ⟨_,hs,.nil _,.sq h,ht⟩
    | tag h =>
      have heq : skipSep a=a := by obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip]
      rw [heq]; exact .inr ⟨_,hs,.nil _,.tag h,ht⟩
    | anchor h =>
      have heq : skipSep a=a := by obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip]
      rw [heq]; exact .inr ⟨_,hs,.nil _,.anchor h,ht⟩
    | alias h =>
      have heq : skipSep a=a := by obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip]
      rw [heq]; exact .inr ⟨_,hs,.nil _,.alias h,ht⟩

/-- Compose original separators into one optional original flow separation.
This retains the exact indentation spaces, comment lines and inline white
run, rather than relying on the permissive skipSep mirror. -/
lemma sep_path_opt {n : Nat} {a b : SurfPos} (h : SepPath n a b) :
    GOpt (SSeparateLines n) a b := by
  induction h with
  | nil => exact .none _
  | cons a b d h _ ih =>
    obtain ⟨c,h⟩ := h
    have hs : SSeparateLines n a b := by
      cases c <;> first | exact h | exact .inline _ _ _ h
    cases ih with
    | none => exact .some _ _ hs
    | some _ hx => exact .some _ _ (L4YAML.Proofs.PreprocessProduction.SSeparateLines_trans hs hx)

theorem flow_real_separation {n : Nat} {s f : SurfPos} (h : Path n s f) (hs : n≤s.col)
    (hnot : skipSep s ≠ skipSep f) :
    GOpt (SSeparateLines n) s (skipSep s) := by
  rcases path_next_with_sep h hs with ⟨he,_⟩|⟨_,_,hsep,_,_⟩
  · contradiction
  · exact sep_path_opt hsep

#print axioms flow_real_separation
#print axioms path_next_with_sep
#print axioms key_sequence_open
#print axioms key_mapping_open
#print axioms path_before_close
#print axioms path_next
#print axioms flow_landing_ge
#print axioms tFlowNodePath
#print axioms path_end
end L4YAML.Tests.Guards.GrammarFlowLayout
