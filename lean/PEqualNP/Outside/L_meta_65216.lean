import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65216

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.and, [2, 17]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.and, [21, 19]⟩, ⟨GateOp.or, [20, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444961 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65216

theorem PEqualNP.Outside.L_meta_65216 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444961 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65216.witness, PEqualNP.Outside.L_meta_65216.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65216.witness_represents⟩
