import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65204

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.or, [19, 10]⟩, ⟨GateOp.and, [21, 17]⟩, ⟨GateOp.or, [22, 20]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444899 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65204

theorem PEqualNP.Outside.L_meta_65204 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444899 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65204.witness, PEqualNP.Outside.L_meta_65204.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65204.witness_represents⟩
