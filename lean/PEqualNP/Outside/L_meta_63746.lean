import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63746

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.and, [12, 17]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [19, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229571 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63746

theorem PEqualNP.Outside.L_meta_63746 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229571 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63746.witness, PEqualNP.Outside.L_meta_63746.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63746.witness_represents⟩
