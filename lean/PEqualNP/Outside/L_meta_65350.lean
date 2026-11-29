import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65350

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [16, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449287 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65350

theorem PEqualNP.Outside.L_meta_65350 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449287 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65350.witness, PEqualNP.Outside.L_meta_65350.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65350.witness_represents⟩
