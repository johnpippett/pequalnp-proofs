import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62306

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.and, [7, 8]⟩], 16⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576673 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62306

theorem PEqualNP.Outside.L_meta_62306 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576673 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62306.witness, PEqualNP.Outside.L_meta_62306.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62306.witness_represents⟩
