/- Actual continuous completion of mutually inverse interior charts
from genuine full within-domain limits. This is a topological
construction only and requires neither local connectivity of a
physical hole nor analytic regularity of a boundary. -/
module
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Function Filter Topology
namespace GeneralMultibrot.ActualPrimitiveDenseChartExtension
set_option maxHeartbeats 1000000

theorem actual_dense_chart_extension {A B:Set ℂ}{T R:ℂ→ℂ}
    (Tc:ContinuousOn T A) (Rc:ContinuousOn R B)
    (Tm:MapsTo T A B) (Rm:MapsTo R B A)
    (hRT:∀z∈A,R (T z)=z) (hTR:∀z∈B,T (R z)=z)
    (hTl:∀z∈closure A,∃w,Tendsto T (𝓝[A]z) (𝓝 w))
    (hRl:∀z∈closure B,∃w,Tendsto R (𝓝[B]z) (𝓝 w)):
    ∃T' R':ℂ→ℂ,
      ContinuousOn T' (closure A)∧ContinuousOn R' (closure B)∧
      EqOn T' T A∧EqOn R' R B∧
      MapsTo T' (closure A) (closure B)∧MapsTo R' (closure B) (closure A)∧
      (∀z∈closure A,R' (T' z)=z)∧(∀z∈closure B,T' (R' z)=z)∧
      (∀z∈closure A,Tendsto T (𝓝[A]z) (𝓝 (T' z)))∧
      (∀z∈closure B,Tendsto R (𝓝[B]z) (𝓝 (R' z))):=by
  let T':ℂ→ℂ:=extendFrom A T
  let R':ℂ→ℂ:=extendFrom B R
  have hTc:ContinuousOn T' (closure A):=continuousOn_extendFrom subset_rfl hTl
  have hRc:ContinuousOn R' (closure B):=continuousOn_extendFrom subset_rfl hRl
  have hTe:EqOn T' T A:=extendFrom_extends Tc
  have hRe:EqOn R' R B:=extendFrom_extends Rc
  have hTL:∀z∈closure A,Tendsto T (𝓝[A]z) (𝓝 (T' z)):=fun z hz=>tendsto_extendFrom (hTl z hz)
  have hRL:∀z∈closure B,Tendsto R (𝓝[B]z) (𝓝 (R' z)):=fun z hz=>tendsto_extendFrom (hRl z hz)
  have hTm:MapsTo T' (closure A) (closure B):=by
    intro z hz
    letI: (𝓝[A]z).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hz
    exact isClosed_closure.mem_of_tendsto (hTL z hz)
      (mem_of_superset self_mem_nhdsWithin fun x hx=>subset_closure (Tm hx))
  have hRm:MapsTo R' (closure B) (closure A):=by
    intro z hz
    letI:(𝓝[B]z).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hz
    exact isClosed_closure.mem_of_tendsto (hRL z hz)
      (mem_of_superset self_mem_nhdsWithin fun x hx=>subset_closure (Rm hx))
  have hRT':EqOn (R'∘T') id A:=by
    intro z hz
    change R' (T' z)=z
    rw[hTe hz,hRe (Tm hz),hRT _ hz]
  have hTR':EqOn (T'∘R') id B:=by
    intro z hz
    change T' (R' z)=z
    rw[hRe hz,hTe (Rm hz),hTR _ hz]
  exact ⟨T',R',hTc,hRc,hTe,hRe,hTm,hRm,
    fun z hz=>hRT'.of_subset_closure (hRc.comp hTc hTm) continuous_id.continuousOn subset_closure subset_rfl hz,
    fun z hz=>hTR'.of_subset_closure (hTc.comp hRc hRm) continuous_id.continuousOn subset_closure subset_rfl hz,
    hTL,hRL⟩

end GeneralMultibrot.ActualPrimitiveDenseChartExtension
