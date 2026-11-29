import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65272

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.or, [22, 23]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446981 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65272

theorem PEqualNP.Outside.L_meta_65272 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446981 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65272.witness, PEqualNP.Outside.L_meta_65272.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65272.witness_represents⟩
