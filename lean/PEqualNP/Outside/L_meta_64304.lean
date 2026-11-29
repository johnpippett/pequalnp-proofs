import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64304

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [16, 3]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.and, [19, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162913 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64304

theorem PEqualNP.Outside.L_meta_64304 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162913 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64304.witness, PEqualNP.Outside.L_meta_64304.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64304.witness_represents⟩
