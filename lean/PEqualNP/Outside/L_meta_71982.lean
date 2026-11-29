import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71982

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.or, [3, 3]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [19, 5]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563437 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71982

theorem PEqualNP.Outside.L_meta_71982 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563437 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71982.witness, PEqualNP.Outside.L_meta_71982.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71982.witness_represents⟩
