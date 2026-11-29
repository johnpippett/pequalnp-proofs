import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63024

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.and, [18, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770021 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63024

theorem PEqualNP.Outside.L_meta_63024 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770021 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63024.witness, PEqualNP.Outside.L_meta_63024.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63024.witness_represents⟩
