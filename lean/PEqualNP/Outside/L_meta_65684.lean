import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65684

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.and, [2, 0]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362465 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65684

theorem PEqualNP.Outside.L_meta_65684 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362465 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65684.witness, PEqualNP.Outside.L_meta_65684.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65684.witness_represents⟩
