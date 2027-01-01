/- Pairwise common R,C are maxima of the two actual uniform
physical size and disk-lift endpoint bounds. The charts, paths,
covers, pins, and exact comparison families remain unchanged. -/
module
public import GeneralMultibrot.ActualB13ActualSideFromLastClasses
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 2600000

def actualSideMetricsEnlargeBounds
    {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l:ℕ}{r Λ R C δ R' C':ℝ}
    (M:ActualSideMetrics hd c p l r Λ R C δ)(hR:0<R)(hRR:R≤R')(hCC:C≤C'):
    ActualSideMetrics hd c p l r Λ R' C' δ:={
      χ:=M.χ
      ρ:=M.ρ
      τ:=M.τ
      σ:=M.σ
      qc:=M.qc
      hol:=M.hol
      zero:=M.zero
      sib:=M.sib
      nest:=M.nest
      orb:=M.orb
      root:=M.root
      ρ_pos:=M.ρ_pos
      ρ_sib:=M.ρ_sib
      ρ_nest:=M.ρ_nest
      size:=by
        intro j i hi
        obtain ⟨x,s,hs,hO,hRim,hChild,hLast⟩:=M.size j i hi
        have hS:s/R'≤s/R:=div_le_div_of_nonneg_left hs.le hR hRR
        exact ⟨x,s,hs,fun z hz=>(hO z hz).trans_le (mul_le_mul_of_nonneg_right hRR hs.le),
          hS.trans hRim,fun k hk hp=>hS.trans (hChild k hk hp),fun k hk hp=>hS.trans (hLast k hk hp)⟩
      τ_pth:=M.τ_pth
      σ_pth:=M.σ_pth
      τ_bdd:=by
        intro j i hi
        obtain ⟨P,hP,h0,hU⟩:=M.τ_bdd j i hi
        refine ⟨P,hP,h0,?_⟩
        intro k hk
        obtain ⟨u,hu,he,hC⟩:=hU k hk
        exact ⟨u,hu,he,hC.trans hCC⟩
      σ_bdd:=by
        intro j i hi
        obtain ⟨P,hP,h0,hU⟩:=M.σ_bdd j i hi
        refine ⟨P,hP,h0,?_⟩
        intro k hk
        obtain ⟨u,hu,he,hC⟩:=hU k hk
        exact ⟨u,hu,he,hC.trans hCC⟩
    }

def actualGeneralSideEnlargeBounds
    {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l:ℕ}{r Λ R C δ R' C':ℝ}
    (S:ActualGeneralSide hd c p l r Λ R C δ)(hR:0<R)(hRR:R≤R')(hCC:C≤C'):
    ActualGeneralSide hd c p l r Λ R' C' δ:={
      toActualSideMetrics:=actualSideMetricsEnlargeBounds S.toActualSideMetrics hR hRR hCC
      ω:=S.ω
      E:=S.E
      Eaux:=S.Eaux
      w:=S.w
      ω_pth:=S.ω_pth
      root_ω_outside:=S.root_ω_outside
      E_step:=S.E_step
      E_pth:=S.E_pth
      Eaux_pth:=S.Eaux_pth
      step:=S.step
      loop:=S.loop
      tail:=S.tail
      last:=S.last
    }

end GeneralMultibrot.ActualB14PieceQc
