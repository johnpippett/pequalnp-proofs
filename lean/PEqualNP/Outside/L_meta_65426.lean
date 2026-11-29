import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65426

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.and, [14, 19]⟩, ⟨GateOp.or, [19, 15]⟩, ⟨GateOp.or, [17, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20328807 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65426

theorem PEqualNP.Outside.L_meta_65426 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20328807 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65426.witness, PEqualNP.Outside.L_meta_65426.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65426.witness_represents⟩
