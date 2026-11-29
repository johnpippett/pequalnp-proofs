import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65796

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.or, [18, 21]⟩, ⟨GateOp.or, [22, 16]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395429 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65796

theorem PEqualNP.Outside.L_meta_65796 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395429 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65796.witness, PEqualNP.Outside.L_meta_65796.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65796.witness_represents⟩
