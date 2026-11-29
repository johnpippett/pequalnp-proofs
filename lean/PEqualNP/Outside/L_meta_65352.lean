import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65352

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [17, 1]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449293 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65352

theorem PEqualNP.Outside.L_meta_65352 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449293 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65352.witness, PEqualNP.Outside.L_meta_65352.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65352.witness_represents⟩
