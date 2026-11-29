import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63756

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 6]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [18, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229606 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63756

theorem PEqualNP.Outside.L_meta_63756 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229606 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63756.witness, PEqualNP.Outside.L_meta_63756.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63756.witness_represents⟩
