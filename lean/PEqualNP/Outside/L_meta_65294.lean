import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65294

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [18, 1]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.and, [20, 19]⟩, ⟨GateOp.or, [16, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447202 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65294

theorem PEqualNP.Outside.L_meta_65294 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447202 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65294.witness, PEqualNP.Outside.L_meta_65294.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65294.witness_represents⟩
