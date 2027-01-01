/- A genuine original marked return, not a Weak-closure point,
supplies a nonzero near-class seed via the very same corrected
fixed-model room law used on the OO frontier. The named center
link is derived from its exact raw survivor, never from location
of the center in the chart. -/
module
public import GeneralMultibrot.ActualPrimitiveChartSeedFromLinkedFamily
public import GeneralMultibrot.ActualPrimitivePuncturedSeedFromNoDecoration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology TauCeti
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveChartRoomSequenceReentry
open GeneralMultibrot.ActualPrimitiveChartNorm
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples (actualReturn)
namespace GeneralMultibrot.ActualPrimitiveOriginalSeedRoom
set_option maxHeartbeats 4500000

/-- The actual retained marked return with physical phase exclusion
already IS the admissible source, without a second planar choice. -/
def originalAdmissible {d p:ℕ}{c:ℂ}(R:MarkedReturnData d p c)
    (hPhase:∀i:ℕ,0 < i → i<p→Disjoint ((criticalIter d c)^[i] ''R.L.U) R.L.V):
    AdmissibleSource d p c:=
  ⟨R.L.U,R.L.V,R.L.Uopen,R.L.Vopen,subset_closure.trans R.L.closureIn,
    littleFill_subset_U R.L R.zero,hPhase,R.L.maps⟩

/-- Equality of exact raw orbit survivor sets is sufficient to
transport the linked center class to the retained physical
source, even if two collars were constructed separately. -/
theorem actual_original_same_raw_link {d p:ℕ}(hd:2≤d){c a:ℂ}{A B:ℝ}
    (R:MarkedReturnData d p c)
    (hRaw:littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈
      closure (narrowPuzzle hd c p A B)})
    (P:MarkedReturnData d p c)
    (hPRaw:littleFill P.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈
      closure (narrowPuzzle hd c p A B)})
    (hP:∀V:Set ℂ,IsOpen V→littleFill P.L⊆V→Linked d p c V a):
    Linked d p c R.L.U a:=by
  exact hP _ R.L.Uopen (by rw [hPRaw,←hRaw];exact littleFill_subset_U R.L)

/-- Original near-class sequence, in its literal selected return
collars, produces eventual membership of samples in the same
strict chart. No closure membership or replacement center input. -/
theorem actual_original_seed_room_eventually
    {d:ℕ}(hd:2≤d){K:Set ℂ}(hK0:(0:ℂ)∈K)
    {δ b B ρ r C:ℝ}(hLaw:UniformRoomLaw d K δ b B ρ r C)
    {G:ℂ→ℂ}(hβ:G 0≠0){U:Set ℂ}
    (X:ModelChart G ((fun z:ℂ=>G 0*z) ''K) U)
    {Uplus:Set ℂ}(hUp:IsOpen Uplus)(hUpc:IsCompact (closure Uplus))
    (hWUp:closure X.W⊆Uplus)
    (hUfit:MapsTo (fun z:ℂ=>z/G 0) (closure Uplus) (thickening (δ*Metric.diam K) K))
    (hQfit:MapsTo (fun z:ℂ=>z/G 0) (closure X.Q) (thickening (δ*Metric.diam K) K))
    (hTfit:MapsTo (fun z:ℂ=>z/G 0) (closure X.W) (thickening (δ*Metric.diam K) K))
    {L:ℝ}(hCap:‖G 0‖*(C*Metric.diam K)<L/2)
    {aModel:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d aModel)
    (hConj:∀z∈K,J (G (G 0*z)/(G 0))=criticalIter d aModel (J z))
    {n:ℕ→ℕ}(hp:∀j,2≤n j+1){c σ a:ℕ→ℂ}
    (R:∀j,MarkedReturnData d (n j+1) (c j))
    (hPhase:∀j i,0 < i → i<n j+1→
      Disjoint ((criticalIter d (c j))^[i] ''(R j).L.U) (R j).L.V)
    (hA:∀j,(scalePolynomial d (n j) (σ j)).eval (c j)≠0)
    (hZ:∀j,criticalOrbit d (c j) (n j+1)≠0)
    (hc4:∀j,‖c j‖<4)
    {N:Set ℂ}(hN:IsOpen N)(hNc:IsPreconnected N)(hKN:K⊆N)
    (hScale:∀j z,z∈N→criticalOrbit d (c j) (n j+1)*z∈(R j).L.U)
    (hg:ContinuousOn (fun z:ℂ=>G (G 0*z)/(G 0)) N)
    (hConvZ:TendstoLocallyUniformlyOn
      (fun j z=>(criticalIter d (c j))^[n j+1] (criticalOrbit d (c j) (n j+1)*z) /
        criticalOrbit d (c j) (n j+1)) (fun z=>G (G 0*z)/(G 0)) atTop N)
    (hConv:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) G atTop Uplus)
    (hLink:∀j,Linked d (n j+1) (c j) (R j).L.U (a j)):
    ∀ᶠ j in atTop,c j∈X.openClass d (n j+1) (coeffScale d (n j) (σ j)) L Uplus (a j):=by
  let A j:=coeffScale d (n j) (σ j)
  let Z j:=criticalOrbit d (c j) (n j+1)
  let D j:=originalAdmissible (R j) (hPhase j)
  have hHUp:X.H⊆Uplus:=subset_closure.trans (X.HW.trans (subset_closure.trans hWUp))
  have h0Up:(0:ℂ)∈Uplus:=hHUp X.zero
  have hβLim:Tendsto (fun j=>A j (c j)*Z j) atTop (𝓝 (G 0)):=by
    apply (hConv.tendsto_at h0Up).congr
    intro j
    change actualReturn d (n j) (σ j) (c j) 0=_
    rw [GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples.actual_return_at_zero,normalizedCriticalPolynomial_eval]
    rfl
  obtain ⟨hSamples,_⟩:=hLaw (p:=fun j=>n j+1) hp (c:=c) (Z:=Z) (a₀:=a)
    D (fun j=>(R j).component) (fun j=>(R j).bounded) (fun j=>(R j).full)
    (fun _=>rfl) hZ hN hNc hKN hScale hg hConvZ hJ0 hJ hConj hLink
  have hNorm:∀ᶠ j in atTop,X.nr d (n j+1) (A j) (c j)<X.R:=by
    have hW:=((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact X.Wcompact).1
      (hConv.mono hWUp))
    rw [Metric.tendstoUniformlyOn_iff] at hW
    filter_upwards [hW _ (half_pos X.Rpos)] with j hj
    have hN':chartNorm d (n j+1) (A j) G (closure X.W) X.Wcompact X.gcont (c j)≤X.R/2:=
      (actual_chart_norm_pointwise d (n j+1) (A j) G (closure X.W) X.Wcompact X.gcont
        (c j) (half_pos X.Rpos).le).2 fun z hz=>by rw [dist_comm];exact (hj z hz).le
    exact hN'.trans_lt (half_lt_self X.Rpos)
  have hQb:IsBounded X.Q:=X.Qcompact.isBounded.subset subset_closure
  have hDomain:IsJordanDomain X.Q:=⟨X.Qopen,
    X.QJordan.isConnected_of_isOpen_of_isBounded X.Qopen hQb,hQb,X.QJordan⟩
  have hPath:IsPathConnected X.Q:=X.Qopen.isConnected_iff_isPathConnected.1 hDomain.isConnected
  have hHQ:X.H⊆X.Q:=subset_closure.trans (X.HW.trans (subset_closure.trans X.WQ))
  exact actual_strict_chart_reentry_eventually hd
    (n:=n) (c:=c) (σ:=σ) (a:=a) (Z:=Z)
    (nr:=fun j=>X.nr d (n j+1) (A j) (c j)) (R:=X.R)
    hβ hA hZ (fun _=>rfl) hβLim D hSamples hUpc X.Qcompact X.Wcompact
    hUfit hQfit hTfit X.Qopen hPath (hHQ X.zero) (hHQ X.endMark) hCap
    (Eventually.of_forall hc4) hNorm

end GeneralMultibrot.ActualPrimitiveOriginalSeedRoom
