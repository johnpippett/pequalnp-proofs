import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64952

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.and, [16, 8]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332935 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64952

theorem PEqualNP.Outside.L_meta_64952 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332935 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64952.witness, PEqualNP.Outside.L_meta_64952.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64952.witness_represents⟩
