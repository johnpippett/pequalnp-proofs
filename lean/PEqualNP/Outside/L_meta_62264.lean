import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62264

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [11, 6]⟩, ⟨GateOp.and, [13, 5]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [15, 16]⟩], 17⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572512 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62264

theorem PEqualNP.Outside.L_meta_62264 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572512 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62264.witness, PEqualNP.Outside.L_meta_62264.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62264.witness_represents⟩
