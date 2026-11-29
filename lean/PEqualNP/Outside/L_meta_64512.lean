import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64512

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.or, [20, 7]⟩, ⟨GateOp.and, [22, 21]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291809 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64512

theorem PEqualNP.Outside.L_meta_64512 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291809 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64512.witness, PEqualNP.Outside.L_meta_64512.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64512.witness_represents⟩
