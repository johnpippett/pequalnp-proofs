import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65130

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.and, [21, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398663 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65130

theorem PEqualNP.Outside.L_meta_65130 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398663 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65130.witness, PEqualNP.Outside.L_meta_65130.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65130.witness_represents⟩
