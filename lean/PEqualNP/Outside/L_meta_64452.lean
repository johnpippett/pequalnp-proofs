import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64452

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.and, [15, 4]⟩, ⟨GateOp.or, [16, 3]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [21, 13]⟩, ⟨GateOp.and, [22, 19]⟩, ⟨GateOp.or, [17, 23]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18263266 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64452

theorem PEqualNP.Outside.L_meta_64452 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18263266 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64452.witness, PEqualNP.Outside.L_meta_64452.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64452.witness_represents⟩
