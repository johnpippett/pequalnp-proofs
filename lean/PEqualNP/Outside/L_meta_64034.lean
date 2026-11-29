import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64034

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.and, [7, 15]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17280231 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64034

theorem PEqualNP.Outside.L_meta_64034 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17280231 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64034.witness, PEqualNP.Outside.L_meta_64034.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64034.witness_represents⟩
