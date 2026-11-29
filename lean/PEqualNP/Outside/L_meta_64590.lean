import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64590

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [9, 19]⟩, ⟨GateOp.and, [20, 18]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295012 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64590

theorem PEqualNP.Outside.L_meta_64590 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295012 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64590.witness, PEqualNP.Outside.L_meta_64590.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64590.witness_represents⟩
