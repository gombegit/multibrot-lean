/- Genuine completed QC strip pair, with the exact endpoint lines,
both inverse equations and literal angular deck retained after
taking the true full within-domain limits. -/
module
public import GeneralMultibrot.ActualPrimitiveQCStripBoundaryLimits
public import GeneralMultibrot.ActualPrimitiveStripTileReflection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPrimitiveQCStripBoundaryLimits
open GeneralMultibrot.ActualPrimitiveDenseChartExtension
open GeneralMultibrot.ActualPrimitiveStripTileReflection
namespace GeneralMultibrot.ActualPrimitiveQCStripClosedPair
set_option maxHeartbeats 2000000

theorem actual_QC_strip_closed_pair {h k κ:ℝ}(hh:0<h)(hk:0<k)
    (hκ:0≤κ)(hκ1:κ<1){T R:ℂ→ℂ}{e e':ℤ}
    (P:QCStripMap h k κ T e)(Q:QCStripMap k h κ R e')
    (hRT:∀z∈verticalStrip h,R (T z)=z)
    (hTR:∀z∈verticalStrip k,T (R z)=z):
    ∃T' R':ℂ→ℂ,ClosedStripPair h k T' R'∧
      EqOn T' T (verticalStrip h)∧EqOn R' R (verticalStrip k)∧
      (∀z∈closedBand h,∀n:ℤ,T' (z+(n:ℂ)*I)=T' z+((e*n:ℤ):ℂ)*I)∧
      (∀z∈closedBand k,∀n:ℤ,R' (z+(n:ℂ)*I)=R' z+((e'*n:ℤ):ℂ)*I):=by
  have hL:=actual_QC_strip_all_boundary_limits hh hk hκ hκ1 P
  have hR:=actual_QC_strip_all_boundary_limits hk hh hκ hκ1 Q
  obtain ⟨T',R',hTc,hRc,hTe,hRe,hTm,hRm,hRT',hTR',hTL,hRL⟩:=
    actual_dense_chart_extension P.cont Q.cont P.maps Q.maps hRT hTR
      (fun z hz=>let ⟨w,hw,_,_⟩:=hL z hz;⟨w,hw⟩)
      (fun z hz=>let ⟨w,hw,_,_⟩:=hR z hz;⟨w,hw⟩)
  have hClh:closure (verticalStrip h)=closedBand h:=closure_verticalStrip hh
  have hClk:closure (verticalStrip k)=closedBand k:=closure_verticalStrip hk
  have hTh:∀z∈closedBand h,(z.re=0→(T' z).re=0)∧(z.re=h→(T' z).re=k):=by
    intro z hz
    have hzC:=hClh.symm▸hz
    obtain ⟨w,hw,hlo,hup⟩:=hL z hzC
    letI:(𝓝[verticalStrip h] z).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hzC
    have he:T' z=w:=tendsto_nhds_unique (hTL z hzC) hw
    rw[he];exact ⟨hlo,hup⟩
  have hRh:∀z∈closedBand k,(z.re=0→(R' z).re=0)∧(z.re=k→(R' z).re=h):=by
    intro z hz
    have hzC:=hClk.symm▸hz
    obtain ⟨w,hw,hlo,hup⟩:=hR z hzC
    letI:(𝓝[verticalStrip k] z).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hzC
    have he:R' z=w:=tendsto_nhds_unique (hRL z hzC) hw
    rw[he];exact ⟨hlo,hup⟩
  have hPair:ClosedStripPair h k T' R':=⟨hClh▸hTc,hClk▸hRc,
    by simpa[hClh,hClk] using hTm,by simpa[hClh,hClk] using hRm,
    hClh▸hRT',hClk▸hTR',fun z hz=>(hTh z hz).1,fun z hz=>(hTh z hz).2,
    fun z hz=>(hRh z hz).1,fun z hz=>(hRh z hz).2⟩
  have hTransfer {a:ℝ}{F F':ℂ→ℂ}{p:ℤ}(ha:0<a)
      (hf:ContinuousOn F' (closedBand a))(he:EqOn F' F (verticalStrip a))
      (hDeck:∀z∈verticalStrip a,∀n:ℤ,F (z+(n:ℂ)*I)=F z+((p*n:ℤ):ℂ)*I):
      ∀z∈closedBand a,∀n:ℤ,F' (z+(n:ℂ)*I)=F' z+((p*n:ℤ):ℂ)*I:=by
    intro z hz n
    let A:ℂ→ℂ:=fun w=>w+(n:ℂ)*I
    have hA:Continuous A:=by unfold A;fun_prop
    have hAm:MapsTo A (closedBand a) (closedBand a):=by
      intro w hw;simpa[A,closedBand] using hw
    have hAE:EqOn (F'∘A) (fun w=>F' w+((p*n:ℤ):ℂ)*I) (verticalStrip a):=by
      intro w hw
      change F' (A w)=F' w+((p*n:ℤ):ℂ)*I
      have hw':A w∈verticalStrip a:=by simpa[A,verticalStrip] using hw
      rw[he hw',he hw];exact hDeck w hw n
    exact hAE.of_subset_closure (hf.comp hA.continuousOn hAm) (hf.add continuousOn_const)
      (fun w hw=>⟨hw.1.le,hw.2.le⟩) (by rw[closure_verticalStrip ha];exact subset_rfl) hz
  exact ⟨T',R',hPair,hTe,hRe,hTransfer hh hPair.Tc hTe P.deck,hTransfer hk hPair.Rc hRe Q.deck⟩
end GeneralMultibrot.ActualPrimitiveQCStripClosedPair
