import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63694

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [15, 2]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.and, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16224353 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63694

theorem PEqualNP.Outside.L_meta_63694 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16224353 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63694.witness, PEqualNP.Outside.L_meta_63694.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63694.witness_represents⟩
