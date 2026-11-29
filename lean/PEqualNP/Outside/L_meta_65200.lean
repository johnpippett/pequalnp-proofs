import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65200

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [2, 16]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.or, [17, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444834 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65200

theorem PEqualNP.Outside.L_meta_65200 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444834 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65200.witness, PEqualNP.Outside.L_meta_65200.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65200.witness_represents⟩
