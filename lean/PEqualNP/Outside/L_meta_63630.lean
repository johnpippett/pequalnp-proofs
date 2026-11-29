import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63630

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [20, 16]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096484 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63630

theorem PEqualNP.Outside.L_meta_63630 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096484 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63630.witness, PEqualNP.Outside.L_meta_63630.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63630.witness_represents⟩
