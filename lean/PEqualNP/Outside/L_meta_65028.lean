import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65028

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18395462 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65028

theorem PEqualNP.Outside.L_meta_65028 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18395462 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65028.witness, PEqualNP.Outside.L_meta_65028.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65028.witness_represents⟩
