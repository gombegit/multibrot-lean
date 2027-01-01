/- Borel replacement for literal raw proper-class tests. The local
input is the genuine same-source free-or-interior ordinal block, not
an assumed Borel or locally constant class function. The exact raw
gap path is pinned by its affine physical formula. -/
module
public import GeneralMultibrot.ActualALWholeOrdinalGapBlock
public import GeneralMultibrot.ActualALRawProperClassConstancy
public import GeneralMultibrot.ActualALRelativeOpenClassMeasurable
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped unitInterval
open GeneralMultibrot.RouteArcCount GeneralMultibrot.RouteOrder
open GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualALRawProperClassConstancy
open GeneralMultibrot.ActualALRelativeOpenClassMeasurable
namespace GeneralMultibrot.ActualALRawOrdinalClassBorel
set_option maxHeartbeats 1400000
local notation "J₀"=> ((Ioo (0:ℝ) 1) : Type _)

/-- A finite contact atlas yields this exact geometric local block:
same count and same ordinal affine formula, and all points of an
ordinal are either in one physical interior or in the actual free
domain with a joint proper path. No class assertion occurs in it. -/
theorem actual_raw_ordinal_class_borel
    {B:Set ℝ}(hB:MeasurableSet B)
    {X:Set ℂ}(N:B→ℕ)(t:ℕ→B→ℝ)(g:B→ℝ→ℂ)
    (free:ℕ→Set B)
    (hFree:∀k x,x∈free k↔k<N x∧g x ((t k x+t (k+1) x)/2)∈X)
    (γ:∀k x,x∈free k→J₀→X)
    (hγ:∀k x hx u,(γ k x hx u:ℂ)=g x (t k x+(u:ℝ)*(t (k+1) x-t k x)))
    (hLocal:∀x:B,∃ε>0,
      (∀y:B,|y.val-x.val|<ε→N y=N x)∧
      ∀k:ℕ,k<N x→
      ((∀y:B,|y.val-x.val|<ε → g y ((t k y+t (k+1) y)/2)∉X)∨
        ((∀y:B,|y.val-x.val|<ε → g y ((t k y+t (k+1) y)/2)∈X)∧
          ∀y:B,|y.val-x.val|<ε→
            ∃G:unitInterval×J₀→X,IsProperMap G∧
              (∀u:J₀,(G (0,u):ℂ)=g x (t k x+(u:ℝ)*(t (k+1) x-t k x)))∧
              ∀u:J₀,(G (1,u):ℂ)=g y (t k y+(u:ℝ)*(t (k+1) y-t k y)))))
    {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {Q:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) Q h)(L:LowSystem H)
    (C:PhysicalHoles U K)(Ex:EndExhaustion (U:=U) (K:=K) Q h)
    (q:X→physicalDomain U K)(hq:IsProperMap q):
    (∀k,MeasurableSet (Subtype.val '' {x:B|∃hx:x∈free k,PTriv (γ k x hx)}))∧
    ∀k (α:Arc Q h),MeasurableSet (Subtype.val '' {x:B|∃hx:x∈free k,
      ∃P:MarkedPath (Y:=physicalDomain U K) α,P.path=q∘γ k x hx}):=by
  classical
  have hl(k:ℕ)(x:B):∃ε>0,∀y:B,|y.val-x.val|<ε→
      ((x∉free k∧y∉free k)∨
        ∃hx:x∈free k,∃hy:y∈free k,PHom (γ k x hx) (γ k y hy)):=by
    obtain ⟨ε,hε,hN,hGap⟩:=hLocal x
    refine ⟨ε,hε,?_⟩
    intro y hy
    by_cases hk:k<N x
    · rcases hGap k hk with hBad|⟨hGood,hHom⟩
      · exact Or.inl ⟨fun hx=>hBad x (by simpa using hε) ((hFree k x).1 hx).2,
          fun hy'=>hBad y hy ((hFree k y).1 hy').2⟩
      · have hx':x∈free k:=(hFree k x).2 ⟨hk,hGood x (by simpa using hε)⟩
        have hy':y∈free k:=(hFree k y).2 ⟨by rw [hN y hy];exact hk,hGood y hy⟩
        obtain ⟨G,hG,h0,h1⟩:=hHom y hy
        exact Or.inr ⟨hx',hy',G,hG,
          fun u=>Subtype.ext ((h0 u).trans (hγ k x hx' u).symm),
          fun u=>Subtype.ext ((h1 u).trans (hγ k y hy' u).symm)⟩
    · exact Or.inl ⟨fun hx=>hk ((hFree k x).1 hx).1,
        fun hy'=>hk (by rw [←hN y hy];exact ((hFree k y).1 hy').1)⟩
  constructor
  · intro k
    apply actual_relative_open_label_class_measurable hB
    apply isOpen_iff_mem_nhds.2
    intro x hx
    obtain ⟨hx',hTx⟩:=hx
    obtain ⟨ε,hε,hE⟩:=hl k x
    let V:Set B:={y| |y.val-x.val|<ε}
    have hVo:IsOpen V:=isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
    apply mem_of_superset (hVo.mem_nhds (show x∈V by simpa [V] using hε))
    intro y hy
    rcases hE y hy with hN|⟨hx'',hy',hP⟩
    · exact False.elim (hN.1 hx')
    · exact ⟨hy',(actual_raw_propclass_constant hP).1 hTx⟩
  · intro k α
    apply actual_relative_open_label_class_measurable hB
    apply isOpen_iff_mem_nhds.2
    intro x hx
    obtain ⟨hx',hTx⟩:=hx
    obtain ⟨ε,hε,hE⟩:=hl k x
    let V:Set B:={y| |y.val-x.val|<ε}
    have hVo:IsOpen V:=isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
    apply mem_of_superset (hVo.mem_nhds (show x∈V by simpa [V] using hε))
    intro y hy
    rcases hE y hy with hN|⟨hx'',hy',hP⟩
    · exact False.elim (hN.1 hx')
    · exact ⟨hy',(actual_raw_markedclass_constant H L C Ex q hq α hP).1 hTx⟩
end GeneralMultibrot.ActualALRawOrdinalClassBorel
