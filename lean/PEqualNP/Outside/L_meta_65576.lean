import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65576

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.and, [14, 8]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [16, 9]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [19, 6]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 20]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359431 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65576

theorem PEqualNP.Outside.L_meta_65576 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359431 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65576.witness, PEqualNP.Outside.L_meta_65576.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65576.witness_represents⟩
