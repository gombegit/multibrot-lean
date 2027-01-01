/-
Private general-degree Multibrot. Counting true exterior gates of a
physical Jordan cell: every endpoint produces a simple boundary arm;
the per-vertex sign injection into Bool then gives at most two arms
per adjacent true dividing center. This is not a graph-valence axiom.
-/
module
public import GeneralMultibrot.ActualOldGateCount

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOldGateCount GeneralMultibrot.ActualJordanBoundaryArms
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualOldGateCardinality
set_option maxHeartbeats 1600000

/-- Exact endpoint phase function of finite genuine angular gates. -/
def endpoint {ι:Type*} (A B:ι→ℝ) (ij:ι×Bool):ℝ:=if ij.2 then B ij.1 else A ij.1

/-- At most as many true angular gates as adjacent actual vertices.
The only angular combinatorial input, distinct endpoint phases, is
the natural condition proved by the genuine difference of adjacent
gates and actual Jordan no-double-side theorem. -/
theorem actual_gate_card_le_adjacent_vertices {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) {Ω X:Set ℂ} (hΩ:TauCeti.IsJordanDomain Ω) (hX:X.Finite)
    {H:ℝ} (hH:0<H) {ι:Type*} [Finite ι] {A B:ι→ℝ}
    (hAB:∀i,A i<B i)
    (hGate:∀i,physicalStrip hd c '' (Ioo 0 H×ˢIoo (A i) (B i))⊆Ω)
    {b:(ι×Bool)→ℂ} (hb:∀k,b k∈X)
    (hLand:∀k,endpoint A B k∈landingAngles d hd c (b k))
    (hNo:∀k,Disjoint (actualClosedRay hd c (endpoint A B k) (b k)) Ω)
    (hEnd:Injective (fun k=>phaseAngle (endpoint A B k))) :
    Nat.card ι≤Nat.card ↥(X∩frontier Ω) := by
  classical
  let E:=endpoint A B
  let ρ:ι×Bool→ℂ:=fun k=>physicalStrip hd c (H,E k)
  have hθ(k:ι×Bool):E k∈Icc (A k.1) (B k.1):=by
    rcases k with ⟨i,s⟩;cases s <;> simp [E,endpoint,(hAB i).le]
  have hArm(k:ι×Bool):completedRay hd c (E k) (b k) '' Icc 0 H⊆frontier Ω:=
    actual_gate_endpoint_arm_in_frontier hd hc hΩ.isOpen (hAB k.1) hH (hθ k) (hLand k) (hNo k) (hGate k.1)
  choose γ hγ hgRange using (fun k=>actual_truncated_arm_path hd hc hH (hLand k))
  have hgSub(k:ι×Bool):range (γ k)⊆frontier Ω:=by rw [hgRange k];exact hArm k
  let v:ι×Bool→↥(X∩frontier Ω):=fun k=>⟨b k,hb k,hgSub k ⟨0,(γ k).source⟩⟩
  have hDis(k l:ι×Bool)(hne:k≠l):range (γ k)∩range (γ l)⊆{b k}:=by
    intro z hz
    rw [hgRange k,hgRange l] at hz
    obtain ⟨⟨s,hs,hsz⟩,⟨t,ht,htz⟩⟩:=hz
    have hGL(k:ι×Bool):Tendsto (fun u=>physicalStrip hd c (u,E k)) (𝓝[>] 0) (𝓝 (b k)):=by
      simp only [physicalStrip_eq_angle_ray];exact hLand k
    have hsG:=completedRay_green hd hc (hGL k) s hs.1
    have htG:=completedRay_green hd hc (hGL l) t ht.1
    have he:s=t:=by rw [hsz] at hsG;rw [htz] at htG;exact hsG.symm.trans htG
    rcases hs.1.eq_or_lt with h|h
    · rw [←h] at hsz
      simpa [completedRay,extendLanding] using hsz.symm
    · have ht0:0<t:=he ▸ h
      have heq:physicalStrip hd c (s,E k)=physicalStrip hd c (t,E l):=by
        simpa [completedRay,extendLanding,h,ht0] using hsz.trans htz.symm
      obtain ⟨_,j,hj⟩:=(physicalStrip_fibers hd hc h ht0).mp heq
      exact (hne (hEnd (phaseAngle_eq_iff.mpr ⟨j,hj⟩).symm)).elim
  let T:=fun p:↥(X∩frontier Ω)=>{k:ι×Bool//v k=p}
  let γp(p:↥(X∩frontier Ω))(k:T p):Path p.1 (ρ k.1):=
    (γ k.1).cast (congrArg Subtype.val k.2.symm) rfl
  have hSign(p:↥(X∩frontier Ω)):∃ s:T p→Bool,Injective s:=by
    apply jordan_boundary_arm_sign_injection hΩ.isJordanCurve_frontier p.2.2 (γp p)
    · intro k
      change Injective ((γ k.1).cast _ _ : unitInterval→ℂ)
      rw [Path.cast_coe];exact hγ k.1
    · intro k
      change range ((γ k.1).cast _ _ : unitInterval→ℂ)⊆frontier Ω
      rw [Path.cast_coe];exact hgSub k.1
    · intro k l hne
      change range ((γ k.1).cast _ _ : unitInterval→ℂ)∩range ((γ l.1).cast _ _ : unitInterval→ℂ)⊆{p.1}
      rw [Path.cast_coe,Path.cast_coe,←show b k.1=p.1 from congrArg Subtype.val k.2]
      exact hDis k.1 l.1 (fun e=>hne (Subtype.ext e))
  choose s hs using hSign
  let f:ι×Bool→↥(X∩frontier Ω)×Bool:=fun k=>⟨v k,s (v k) ⟨k,rfl⟩⟩
  have hf:Injective f:=by
    intro k l he
    have hvl:v k=v l:=congrArg Prod.fst he
    have hTran (w:ι×Bool) (p:↥(X∩frontier Ω)) (e:v w=p):
        s p ⟨w,e⟩=s (v w) ⟨w,rfl⟩:=by subst p;rfl
    have hsl:s (v k) ⟨k,rfl⟩=s (v k) ⟨l,hvl.symm⟩:=by
      have e:=congrArg Prod.snd he
      change s (v k) ⟨k,rfl⟩=s (v l) ⟨l,rfl⟩ at e
      exact e.trans (hTran l (v k) hvl.symm).symm
    exact congrArg (fun w:T (v k)=>w.1) (hs (v k) hsl)
  letI:Finite ↥(X∩frontier Ω):=(hX.subset inter_subset_left).to_subtype
  have hCards:=Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod,Nat.card_prod] at hCards
  have hBool:Nat.card Bool=2:=by rw [Nat.card_eq_fintype_card];decide
  rw [hBool] at hCards
  omega

end GeneralMultibrot.ActualOldGateCardinality
