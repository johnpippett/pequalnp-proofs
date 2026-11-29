import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64578

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.and, [21, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294977 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64578

theorem PEqualNP.Outside.L_meta_64578 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294977 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64578.witness, PEqualNP.Outside.L_meta_64578.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64578.witness_represents⟩
