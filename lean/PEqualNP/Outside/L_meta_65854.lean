import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65854

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [11, 11]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [12, 3]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [4, 18]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.and, [22, 21]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20420773 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65854

theorem PEqualNP.Outside.L_meta_65854 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20420773 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65854.witness, PEqualNP.Outside.L_meta_65854.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65854.witness_represents⟩
