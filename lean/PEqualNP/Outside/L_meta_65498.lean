import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65498

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [10, 17]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356294 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65498

theorem PEqualNP.Outside.L_meta_65498 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356294 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65498.witness, PEqualNP.Outside.L_meta_65498.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65498.witness_represents⟩
