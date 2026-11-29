import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65064

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397479 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65064

theorem PEqualNP.Outside.L_meta_65064 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397479 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65064.witness, PEqualNP.Outside.L_meta_65064.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65064.witness_represents⟩
