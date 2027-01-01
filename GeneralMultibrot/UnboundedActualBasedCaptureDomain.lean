/- Actual capture domains in buffered based disks. The physical branch
is P ∘ I ∘ P^{-1}, with actual polynomial return, not a symbolic model.
Source Kurik Transport §7 (Apache 2.0), all degrees. -/
module
public import GeneralMultibrot.UnboundedActualRayCapture
public import GeneralMultibrot.UnboundedMovingActualConf
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualRayCapture GeneralMultibrot.UnboundedMovingActualConf
namespace GeneralMultibrot.UnboundedActualBasedCaptureDomain
set_option maxHeartbeats 1300000

def Dk (k:ℕ)(a:ℝ):Set ℂ:=ball 0 (1-a/k)

structure DiskAt (d n k:ℕ)(c α:ℂ)(P I:ℂ → ℂ)(a₀ q:ℝ):Prop where
  diff:DifferentiableOn ℂ P (ball 0 1)
  zero:P 0=α
  inj:InjOn P (Dk k a₀)
  avoid:∀u∈Dk k a₀,∀l:ℕ,1≤l → l≤n → P u≠criticalOrbit d c l
  inv:InvLift d c P P n (1-a₀/k) I
  contr:∀u∈Dk k a₀,‖I u‖≤q*‖u‖

noncomputable def gOf (k:ℕ)(P I:ℂ → ℂ)(a₀:ℝ)(z:ℂ):ℂ:=P (I (Function.invFunOn P (Dk k a₀) z))

namespace DiskAt
variable {d n k:ℕ}{c α:ℂ}{P I:ℂ → ℂ}{a₀ q:ℝ}(D:DiskAt d n k c α P I a₀ q)
include D

omit D in lemma sub {a:ℝ}(ha:a₀≤a):Dk k a⊆Dk k a₀:=
  ball_subset_ball (by have : a₀/(k:ℝ)≤a/k:=div_le_div_of_nonneg_right ha (Nat.cast_nonneg _);linarith)

omit D in lemma sub1 (ha₀:0≤a₀){a:ℝ}(ha:a₀≤a):Dk k a⊆ball 0 1:=
  (sub ha).trans (ball_subset_ball (sub_le_self _ (div_nonneg ha₀ (Nat.cast_nonneg _))))

lemma inv_pi {u:ℂ}(hu:u∈Dk k a₀):Function.invFunOn P (Dk k a₀) (P u)=u:=
  D.inj (Function.invFunOn_mem ⟨u,hu,rfl⟩) hu (Function.invFunOn_eq ⟨u,hu,rfl⟩)

lemma g_pi {u:ℂ}(hu:u∈Dk k a₀):gOf k P I a₀ (P u)=P (I u):=by unfold gOf;rw [D.inv_pi hu]

lemma I_maps (hq0:0≤q)(hq1:q≤1){a:ℝ}(ha:a₀≤a){u:ℂ}(hu:u∈Dk k a):I u∈Dk k a:=by
  have h1:=D.contr u (sub ha hu)
  unfold Dk at hu ⊢;rw [mem_ball_zero_iff] at hu ⊢
  calc _≤q*‖u‖:=h1
       _≤1*‖u‖:=by gcongr
       _<_:=by rwa [one_mul]

lemma I_iter (hq0:0≤q)(hq1:q≤1){a:ℝ}(ha:a₀≤a)(m:ℕ){u:ℂ}(hu:u∈Dk k a):
    I^[m] u∈Dk k a∧‖I^[m] u‖≤q^m*‖u‖∧(gOf k P I a₀)^[m] (P u)=P (I^[m] u):=by
  induction m with
  |zero=>simp [hu]
  |succ m ih=>
    obtain ⟨h1,h2,h3⟩:=ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h3,D.g_pi (sub ha h1)]
    refine ⟨D.I_maps hq0 hq1 ha h1,?_,rfl⟩
    calc _≤q*‖I^[m] u‖:=D.contr _ (sub ha h1)
         _≤q*(q^m*‖u‖):=by gcongr
         _=_:=by ring

/-- The physical disk image is captured by its actual holomorphic
inverse branch, with uniform contraction measured in based coordinates. -/
lemma domain (hk:0<k)(hq0:0≤q)(hq1:q<1){a:ℝ}(ha₀:0≤a₀)(ha:a₀≤a)(hak:a<k):
    α∈P '' Dk k a∧ContinuousOn (gOf k P I a₀) (P '' Dk k a)∧MapsTo (gOf k P I a₀) (P '' Dk k a) (P '' Dk k a)∧
    (∀z∈P '' Dk k a,(criticalIter d c)^[n] (gOf k P I a₀ z)=z)∧gOf k P I a₀ α=α∧
    ∀z∈P '' Dk k a,Tendsto (fun m=>(gOf k P I a₀)^[m] z) atTop (𝓝 α):=by
  have hkR:0<(k:ℝ):=Nat.cast_pos.2 hk
  have h0:(0:ℂ)∈Dk k a:=by unfold Dk;refine mem_ball_self ?_;rw [sub_pos,div_lt_one hkR];exact hak
  have hsub:=sub (k:=k) ha
  have hrad:0<1-a₀/(k:ℝ):=by
    have :a₀/(k:ℝ)<1:=by rw [div_lt_one hkR];linarith
    linarith
  refine ⟨⟨0,h0,D.zero⟩,?_,?_,?_,?_,?_⟩
  · let E:=DifferentiableOn.toOpenPartialHomeomorph (D.diff.mono (sub1 (k:=k) ha₀ le_rfl)) isOpen_ball D.inj
    have h1:ContinuousOn (Function.invFunOn P (Dk k a₀)) (P '' Dk k a₀):=by
      simpa only [E,DifferentiableOn.toOpenPartialHomeomorph_coe_symm,DifferentiableOn.toOpenPartialHomeomorph_target,Dk] using E.continuousOn_symm
    have hmaps:MapsTo (Function.invFunOn P (Dk k a₀)) (P '' Dk k a) (Dk k a):=by
      rintro _ ⟨u,hu,rfl⟩;rw [D.inv_pi (hsub hu)];exact hu
    exact (D.diff.continuousOn.mono (sub1 ha₀ ha)).comp ((D.inv.diff.continuousOn.mono hsub).comp (h1.mono (image_mono hsub)) hmaps)
      (fun z hz=>D.I_maps hq0 hq1.le ha (hmaps hz))
  · rintro _ ⟨u,hu,rfl⟩;rw [D.g_pi (hsub hu)];exact ⟨I u,D.I_maps hq0 hq1.le ha hu,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩;rw [D.g_pi (hsub hu)];exact D.inv.eq u (hsub hu)
  · rw [←D.zero,D.g_pi (hsub h0),D.inv.zero]
  · rintro _ ⟨u,hu,rfl⟩
    have hcont:ContinuousAt P 0:=D.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hlim:Tendsto (fun m=>I^[m] u) atTop (𝓝 0):=by
      refine squeeze_zero_norm (fun m=>(D.I_iter hq0 hq1.le ha m hu).2.1) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖u‖
    rw [←D.zero]
    exact (hcont.tendsto.comp hlim).congr fun m=>(D.I_iter hq0 hq1.le ha m hu).2.2.symm

lemma capture_seed (hk:0<k)(hq0:0≤q)(hq1:q<1){a:ℝ}(ha₀:0≤a₀)(ha:a₀≤a)(hak:a<k)
    {Y:Bool → ℝ → ℂ}{u:Bool → ℝ → ℂ}{j:ℕ}
    (hLift:∀σ t,t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ) → P (u σ t)=Y σ t)
    (hDisk:∀σ t,t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ) → u σ t∈Dk k a)
    (hStep:∀σ t,t∈Icc ((j*n:ℕ):ℝ) ((j+1)*n:ℕ) → I (u σ t)=u σ (t+n)):
    Captures (criticalIter d c)^[n] n α Y (P '' Dk k a) j (gOf k P I a₀):=by
  obtain ⟨hmem,hcont,hmaps,hinv,hfix,hcontr⟩:=D.domain hk hq0 hq1 ha₀ ha hak
  refine ⟨hmem,hcont,hmaps,hinv,hfix,hcontr,fun σ t ht=>⟨u σ t,hDisk σ t ht,hLift σ t ht⟩,?_⟩
  intro σ t ht
  have ht':t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ):=⟨ht.1,ht.2.trans (by exact_mod_cast Nat.mul_le_mul_right n (by omega:j+1≤j+2))⟩
  have hs:t+n∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ):=by push_cast at ht ⊢;constructor <;> nlinarith [ht.1,ht.2,Nat.cast_nonneg (α:=ℝ) n]
  rw [←hLift σ t ht',D.g_pi (sub ha (hDisk σ t ht')),hStep σ t ht,hLift σ _ hs]

lemma capture_shrink (hd:0<d)(hk:0<k)(hq0:0≤q)(hq1:q<1){a b:ℝ}(ha:a₀≤a)(hab:a≤b)(hbk:b<k)
    {Y:Bool → ℝ → ℂ}{N j m:ℕ}(R:RaysAt d c n Y ((N+2)*n:ℕ))(hjm:j+m≤N)
    (hPow:q^m*(1-a/(k:ℝ))≤1-b/k)
    (hCap:Captures (criticalIter d c)^[n] n α Y (P '' Dk k a) j (gOf k P I a₀)):
    Captures (criticalIter d c)^[n] n α Y (P '' Dk k b) (j+m) (gOf k P I a₀):=by
  have hkR:0<(k:ℝ):=Nat.cast_pos.2 hk
  have hb0:(0:ℂ)∈Dk k b:=by unfold Dk;refine mem_ball_self ?_;rw [sub_pos,div_lt_one hkR];exact hbk
  refine hCap.shrink hd R le_rfl hjm (image_mono (sub hab)) ⟨0,hb0,D.zero⟩ ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩;rw [D.g_pi (sub (ha.trans hab) hu)];exact ⟨I u,D.I_maps hq0 hq1.le (ha.trans hab) hu,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩
    have hh:=D.I_iter hq0 hq1.le ha m hu
    rw [hh.2.2]
    refine ⟨I^[m] u,?_,rfl⟩
    rw [Dk,mem_ball_zero_iff] at hu ⊢
    by_cases hq:q=0
    · cases m with
      |zero=>simpa using hu.trans_le (by simpa using hPow)
      |succ m=>have hnorm:‖I^[m+1] u‖≤0:=by simpa [hq] using hh.2.1
               exact hnorm.trans_lt (by rw [sub_pos,div_lt_one hkR];exact hbk)
    · exact hh.2.1.trans_lt ((mul_lt_mul_of_pos_left hu (pow_pos (lt_of_le_of_ne hq0 (Ne.symm hq)) m)).trans_le hPow)

end DiskAt
end GeneralMultibrot.UnboundedActualBasedCaptureDomain
