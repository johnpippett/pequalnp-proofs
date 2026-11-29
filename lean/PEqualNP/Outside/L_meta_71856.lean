import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71856

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [10, 5]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [15, 15]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [19, 3]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.not, [20]⟩, ⟨GateOp.and, [17, 23]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530659 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71856

theorem PEqualNP.Outside.L_meta_71856 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530659 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71856.witness, PEqualNP.Outside.L_meta_71856.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71856.witness_represents⟩
