module
public import OwnerSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.RegisterWitness

/- Reconstruction from the published Owner interface, not recovery of the
   missing reviewed bytes. Capstone 7.7 through the strict R2 consumers.
   The original question, key slot and grammar endpoint are preserved;
   only the actual current proper-ancestor domain is restricted. -/
lemma Owner.restrictOriginal {start gram : SurfPos} {before after : ScannerState}
    {column : Nat} (original : Owner start gram before column)
    (cover : ∀ older ∈ markedCols after, older < column → older ∈ markedCols before) :
    Owner start gram after column := by
  obtain ⟨question,slot,token,key,complete,ancestors⟩ := original
  exact ⟨question,slot,token,key,complete,
    fun older marked below => ancestors older (cover older marked below) below⟩

lemma Owner.preprocessOriginal {start gram : SurfPos} {before after : ScannerState}
    {column : Nat} {c : Char} (original : Owner start gram before column)
    (step : scanNextToken_preprocess before = .ok (some (after,c))) :
    Owner start gram after column :=
  original.restrictOriginal (fun older marked _ =>
    (preprocess_markedCols step (MarkedColsIn.self before)).mem marked)

lemma Owner.scanValueOriginal {start gram : SurfPos} {before after : ScannerState}
    {column : Nat} (original : Owner start gram before column)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (step : scanValue before = .ok after) : Owner start gram after column :=
  original.restrictOriginal (fun older marked _ =>
    (scanValue_markedCols step (MarkedColsIn.self before) slots).mem marked)

lemma Owner.contentOriginal {start gram : SurfPos} {before after : ScannerState}
    {column : Nat} {c : Char} (original : Owner start gram before column)
    (step : scanNextToken_dispatchContent before c = .ok after) :
    Owner start gram after column :=
  original.restrictOriginal (fun older marked _ =>
    (dispatchContent_markedCols step (MarkedColsIn.self before)).mem marked)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
