import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63650

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.and, [20, 17]⟩, ⟨GateOp.or, [6, 19]⟩, ⟨GateOp.and, [18, 22]⟩, ⟨GateOp.or, [23, 21]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16132391 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63650

theorem PEqualNP.Outside.L_meta_63650 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16132391 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63650.witness, PEqualNP.Outside.L_meta_63650.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63650.witness_represents⟩
