import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65940

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [1, 18]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [11, 20]⟩, ⟨GateOp.or, [23, 22]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426913 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65940

theorem PEqualNP.Outside.L_meta_65940 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426913 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65940.witness, PEqualNP.Outside.L_meta_65940.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65940.witness_represents⟩
