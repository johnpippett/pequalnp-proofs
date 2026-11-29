import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63054

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771044 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63054

theorem PEqualNP.Outside.L_meta_63054 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771044 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63054.witness, PEqualNP.Outside.L_meta_63054.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63054.witness_represents⟩
