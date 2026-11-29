import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64786

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.and, [13, 4]⟩, ⟨GateOp.and, [16, 5]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326758 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64786

theorem PEqualNP.Outside.L_meta_64786 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326758 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64786.witness, PEqualNP.Outside.L_meta_64786.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64786.witness_represents⟩
