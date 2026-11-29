import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63988

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [10, 19]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.or, [22, 18]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214689 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63988

theorem PEqualNP.Outside.L_meta_63988 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214689 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63988.witness, PEqualNP.Outside.L_meta_63988.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63988.witness_represents⟩
