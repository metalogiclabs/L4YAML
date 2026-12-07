import ActualColonPhase
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.CouplingBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Completing the actual value advances original older trace owners. The
    selected original key and its recursive callback are both consumed.
    Feeds actual value production, then scanner trace converse. -/
lemma TraceOwner.completed_value {start oldGram line colon value gram : SurfPos}
    {live : List Event} {column : Nat} {before after : ScannerState}
    (original : TraceOwner start oldGram live before column)
    (comments : SSLComments oldGram line) (indent : SIndent column line colon)
    (token : GLit ':' colon value)
    (filledS : ∀ ending, SSLComments gram ending → SBlockIndented column .blockOut value ending)
    (filled : ∀ ending, SSLComments gram ending → TBlockIndented column .blockOut value ending [])
    (cover : ∀ older ∈ L4YAML.Proofs.RegisterWitness.markedCols after, older < column →
      older ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    ∀ older ∈ L4YAML.Proofs.RegisterWitness.markedCols after, older < column →
      TraceOwner start gram live after older := by
  rw [TraceOwner] at original
  obtain ⟨question,slot,preEvents,keyEvents,questionToken,keyS,_,_,key,_,coupled,retained⟩ := original
  intro older marked below
  have advanced := retained gram after keyEvents cover
    (fun ending endingComments => .mk _ _ _ _
      (.explicit _ _ _ _ _ _ _ questionToken (keyS line comments) indent token (filledS ending endingComments)) (.nil _ _))
    (fun ending endingComments => by
    simpa only [List.append_nil] using TCompactMap.mk column question ending ending (keyEvents++[]) []
      (TBlockMapEntry.explicit column question slot line colon value ending keyEvents []
        questionToken (key line comments) indent token (filled ending endingComments)) (.nil _ _))
    older (cover older marked below) below
  simpa only [coupled] using advanced

/-- S-side ancestor demand comes from the SAME original key and completed
    value. No completed ancestor owner or desired ExplValueLine is supplied.
    Feeds the strict R2 value-line consumers. -/
lemma Owner.completed_value_lines {start oldGram line colon value gram : SurfPos}
    {column : Nat} {before after : ScannerState}
    (original : Owner start oldGram before column)
    (comments : SSLComments oldGram line) (indent : SIndent column line colon)
    (token : GLit ':' colon value)
    (filled : ∀ ending, SSLComments gram ending → SBlockIndented column .blockOut value ending)
    (cover : ∀ older ∈ L4YAML.Proofs.RegisterWitness.markedCols after, older < column →
      older ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    ∀ older ∈ L4YAML.Proofs.RegisterWitness.markedCols after, older < column →
      ∀ ending, SSLComments gram ending → ExplValueLine start older ending := by
  obtain ⟨question,slot,questionToken,key,_,ancestors⟩ := original
  intro older marked below ending endingComments
  exact ancestors older (cover older marked below) below ending
    (.explicit _ _ _ _ _ _ _ questionToken (key line comments) indent token (filled ending endingComments))
    ending (.nil _ _)

/-- Completed real value at the CURRENT scanner cursor. The return packet
    keeps its arbitrary mapping tail; original older owners keep their
    recursive callbacks. column is the grammar obligation, not a mode. -/
structure CompletedValueTraceOrigins (start : SurfPos) (prior : List Event) (sc : ScannerState) : Prop where
  active : ∃ (gram scan : SurfPos) (column : Nat), ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
    (∀ ending, SSLComments gram ending →
      TResumeFrames (TLYamlStream start) [L4YAML.Proofs.IndentStackCover.FrameLevel.map column] ending prior) ∧
    (∀ older ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, TraceOwner start gram prior sc older) ∧
    (∀ older ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      ∀ ending, SSLComments gram ending → ExplValueLine start older ending)
  live : ∃ (block scan : SurfPos) (closed opened : List Event),
    DocBridge.TSLYamlStream start sc block closed opened [] ∧
    TPendingNode start sc false block scan closed opened [] ∧ ScannerSurfCorr sc scan ∧ closed++opened=prior

lemma CompletedValueTraceOrigins.depth0 {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : CompletedValueTraceOrigins start prior sc) : TDepth0 start sc := by
  obtain ⟨block,scan,closed,opened,state,pending,corr,_⟩ := phase.live
  exact ⟨false,block,scan,closed,opened,[],state,pending,corr,by intro h; cases h⟩

/-- Every surviving original owner is now BOTH S and T, projected from
    the SAME question/key and retained recursive callback. -/
lemma CompletedValueTraceOrigins.original_owners {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : CompletedValueTraceOrigins start prior sc) :
    ∃ gram scan, ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
      ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, Owner start gram sc c ∧ TraceOwner start gram prior sc c := by
  obtain ⟨gram,scan,_,corr,white,_,owners,_⟩ := phase.active
  exact ⟨gram,scan,corr,white,fun c marked => ⟨(owners c marked).surface,owners c marked⟩⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
