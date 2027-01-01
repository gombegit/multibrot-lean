/- Every actual short ray landing at a newborn point near a
parabolic root comes from a genuinely neutral root ray. Two distinct
base co-landing short phases then exclude all short rays on a
satellite newborn cycle or on at least one primitive newborn cycle. -/
module
public import GeneralMultibrot.ActualNeutralShortOrbits
public import GeneralMultibrot.ActualSatelliteNewbornNoShort
public import GeneralMultibrot.PeriodicRaySnail
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairPersistence GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualNeutralShortOrbits GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualBornShortPhaseSelection
set_option maxHeartbeats 2300000

theorem actual_born_short_from_neutral {d n:ℕ}(hd:2 ≤ d)(hn:0 < n)
    {U:Set ℂ}{r b:ℂ}(hr:r∈multibrotSet d)(hb:cycleMultiplier d r b n=1)
    {X:ℂ→ℂ}(hXt:Tendsto X (𝓝[U]r) (𝓝 b)):
    ∀ᶠ c in 𝓝[U]r,c∈multibrotSet d→∀u:ℂ,‖u‖=1→u^(d^n)=u→
      Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 (X c))→
      u∈ neutralShortPhases d hd r n:=by
  let χ:=fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2
  let A:=eventualPhaseSet d 0 n
  have hA:A.Finite:=eventualPhaseSet_finite hd hn
  have hOne(u:ℂ)(hu:u∈A):∀ᶠ c in 𝓝[U]r,c∈multibrotSet d→
      Tendsto (DynamicalRays.rayPt χ c u) (𝓝[>]0) (𝓝 (X c))→u∈neutralShortPhases d hd r n:=by
    have huP:u^(d^n)=u:=by simpa using hu.2
    obtain ⟨z,hz,_,hzL⟩:=periodic_ray_lands hd (globalChart d hd) hr hu.1 hn huP
    have hSn:=PeriodicRaySnail.periodic_ray_snail hd (globalChart d hd) hr hu.1 hn huP hzL
    rw [deriv_iterate_eq_cycleMultiplier] at hSn
    rcases hSn with hNeutral|hRep
    · exact .of_forall (fun _ _ _=>⟨hu.1,huP,z,⟨hn,hz⟩,by rw [hNeutral,norm_one],hzL⟩)
    · have hzb:z≠b:=by intro he;subst z;rw [hb,norm_one] at hRep;exact (lt_irrefl _) hRep
      obtain ⟨ψ,hψ0,hψ,hψfix⟩:=exists_periodic_branch hz
        (fun he=>by rw [he,norm_one] at hRep;exact (lt_irrefl _) hRep)
      have hL:=eventually_unbroken_ray_lands_on_repelling_branch hd hr hu.1 hn huP hz hRep hzL hψ hψ0 hψfix
      have hψt:Tendsto ψ (𝓝[U]r) (𝓝 z):=hψ0 ▸ hψ.tendsto.mono_left nhdsWithin_le_nhds
      have hNe:∀ᶠ c in 𝓝[U]r,ψ c≠X c:=by
        have hN:(z,b)∈(diagonal ℂ)ᶜ:=hzb
        exact (hψt.prodMk_nhds hXt).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hN)
      filter_upwards [nhdsWithin_le_nhds hL,hNe] with c hL' hNe' hcM hxc
      have hLw:=hL'.2
      rw [show actualPeriodicRay d χ c u n=DynamicalRays.rayPt χ c u from by
        funext t;rw [actualPeriodicRay,dif_pos hcM]] at hLw
      exact (hNe' (tendsto_nhds_unique hLw hxc)).elim
  exact (hA.eventually_all.2 hOne).mono fun c hc hcM u hu huP hL=>hc u ⟨hu,by simpa using huP⟩ hcM hL

theorem phase_power_preserves_short {d n i:ℕ}{u:ℂ}(h:u^(d^n)=u):
    (u^(d^i))^(d^n)=u^(d^i):=by rw [←pow_mul,←pow_add,Nat.add_comm,pow_add,pow_mul,h]

theorem periodic_phase_power_injective {d n i:ℕ}{u v:ℂ}
    (hu:u^(d^n)=u)(hv:v^(d^n)=v)(hi:i < n)(he:u^(d^i)=v^(d^i)):u=v:=by
  have he':=(congrArg (fun z:ℂ=>z^(d^(n-i))) he)
  simp only [←pow_mul,←pow_add] at he'
  rwa [show i+(n-i)=n by omega,hu,hv] at he'

def ShortLanding (d:ℕ)(hd:2 ≤ d)(c x:ℂ)(n:ℕ)(u:ℂ):Prop:=
  ‖u‖=1∧u^(d^n)=u∧Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 x)

/-- Any exact n-child point with a short ray in the root parameter
phase orbit also has a distinct short phase, by a literal shifted
co-landing of the two source rays. -/
theorem actual_born_partner_phase {d n:ℕ}(hd:2 ≤ d){c x a b u:ℂ}
    (hc:c∈multibrotSet d)(ha:‖a‖=1)(hb:‖b‖=1)(haP:a^(d^n)=a)(hbP:b^(d^n)=b)(hab:a≠b)
    (hCol:∃y:ℂ,Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c a) (𝓝[>]0) (𝓝 y)∧
      Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c b) (𝓝[>]0) (𝓝 y))
    (hU:ShortLanding d hd c x n u)(hOrb:u∈phaseOrbit d n a):
    ∃v:ℂ,v≠u∧ShortLanding d hd c x n v:=by
  obtain ⟨i,hi,he⟩:=hOrb
  obtain ⟨y,hLa,hLb⟩:=hCol
  have hA:=image_ray_lands hd (globalChart d hd) hc ha i hLa
  have hB:=image_ray_lands hd (globalChart d hd) hc hb i hLb
  rw [←he] at hA
  have hY:orbitPoint d c y i=x:=tendsto_nhds_unique hA hU.2.2
  refine ⟨b^(d^i),?_,⟨by simp [norm_pow,hb],phase_power_preserves_short hbP,?_⟩⟩
  · intro he'
    exact hab (periodic_phase_power_injective haP hbP hi (he.symm.trans he'.symm))
  · rwa [hY] at hB

/-- Pure satellite: all neutral short phases are in a single angular
orbit. Co-landing therefore prevents every short ray on an exact
newborn n-cycle, without assuming its old mark is fixed. -/
theorem actual_satellite_born_no_short {d n:ℕ}(hd:2 ≤ d){c x r a b:ℂ}
    (hc:c∈multibrotSet d)(hx:ExactPeriodicPoint d c x n)
    (ha:‖a‖=1)(hb:‖b‖=1)(haP:a^(d^n)=a)(hbP:b^(d^n)=b)(hab:a≠b)
    (hCol:∃y:ℂ,Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c a) (𝓝[>]0) (𝓝 y)∧
      Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c b) (𝓝[>]0) (𝓝 y))
    (hNeutral:∀u,ShortLanding d hd c x n u→u∈neutralShortPhases d hd r n)
    (hOne:neutralShortPhases d hd r n⊆phaseOrbit d n a):
    ∀u:ℂ,¬ShortLanding d hd c x n u:=by
  intro u hu
  have hU:=hOne (hNeutral u hu)
  obtain ⟨v,hvNe,hv⟩:=actual_born_partner_phase hd hc ha hb haP hbP hab hCol hu hU
  exact hvNe (phaseOrbit_same_landing_unique hd hc ha haP hU (hOne (hNeutral v hv)) hu.2.2 hv.2.2 hx)

/-- Primitive: if both distinct newborn cycles carried a short ray,
one cycle would carry both available angular orbits. The second
would then lie on that cycle. -/
theorem actual_primitive_one_born_no_short {d n:ℕ}(hd:2 ≤ d){c x y r a b a':ℂ}
    (hc:c∈multibrotSet d)(hx:ExactPeriodicPoint d c x n)(hy:ExactPeriodicPoint d c y n)
    (hDiff:∀i < n,y≠orbitPoint d c x i)
    (ha:‖a‖=1)(hb:‖b‖=1)(haP:a^(d^n)=a)(hbP:b^(d^n)=b)(hab:a≠b)
    (ha'N:‖a'‖=1)(ha'P:a'^(d^n)=a')
    (hCol:∃z:ℂ,Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c a) (𝓝[>]0) (𝓝 z)∧
      Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c b) (𝓝[>]0) (𝓝 z))
    (hX:∀u,ShortLanding d hd c x n u→u∈neutralShortPhases d hd r n)
    (hY:∀u,ShortLanding d hd c y n u→u∈neutralShortPhases d hd r n)
    (hTwo:neutralShortPhases d hd r n⊆phaseOrbit d n a∪phaseOrbit d n a'):
    (∀u:ℂ,¬ShortLanding d hd c x n u)∨(∀u:ℂ,¬ShortLanding d hd c y n u):=by
  by_contra! h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩:=h
  have hNoShare {a₀:ℂ}(ha₀:‖a₀‖=1)(hP:a₀^(d^n)=a₀){s t:ℂ}
      (hs:ShortLanding d hd c x n s)(ht:ShortLanding d hd c y n t)
      (hsO:s∈phaseOrbit d n a₀)(htO:t∈phaseOrbit d n a₀):False:=by
    obtain ⟨i,hi,he⟩:=phaseOrbit_cycle_disjoint hd hc ha₀ hP hsO htO hs.2.2 ht.2.2 hx.periodic
    exact hDiff i hi he
  rcases hTwo (hX u hu) with huA|huA'
  · rcases hTwo (hY v hv) with hvA|hvA'
    · exact hNoShare ha haP hu hv huA hvA
    · obtain ⟨w,hwNe,hw⟩:=actual_born_partner_phase hd hc ha hb haP hbP hab hCol hu huA
      rcases hTwo (hX w hw) with hwA|hwA'
      · exact hwNe (phaseOrbit_same_landing_unique hd hc ha haP huA hwA hu.2.2 hw.2.2 hx)
      · exact hNoShare ha'N ha'P hw hv hwA' hvA'
  · rcases hTwo (hY v hv) with hvA|hvA'
    · obtain ⟨w,hwNe,hw⟩:=actual_born_partner_phase hd hc ha hb haP hbP hab hCol hv hvA
      rcases hTwo (hY w hw) with hwA|hwA'
      · exact hwNe (phaseOrbit_same_landing_unique hd hc ha haP hvA hwA hv.2.2 hw.2.2 hy)
      · exact hNoShare ha'N ha'P hu hw huA' hwA'
    · exact hNoShare ha'N ha'P hu hv huA' hvA'

end GeneralMultibrot.ActualBornShortPhaseSelection
