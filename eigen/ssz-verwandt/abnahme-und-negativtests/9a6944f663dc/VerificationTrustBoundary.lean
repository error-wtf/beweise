import SourceArtifactBinding
namespace Audit
theorem hash_match_not_truth {α β : Type} (hash : α → β) (e : α) : ¬ (∀ Q : Prop, hash e = hash e → Q) := fun h => h False rfl
end Audit
