import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65212

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [1, 18]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444933 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65212

theorem PEqualNP.Outside.L_meta_65212 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444933 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65212.witness, PEqualNP.Outside.L_meta_65212.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65212.witness_represents⟩
