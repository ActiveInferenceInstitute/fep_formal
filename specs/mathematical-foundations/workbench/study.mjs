// Typed experiment inputs are the single source for the UI, fragments and replay.
export function studies(model, tables) {
  const numeric = (label, value, max, step = 1, min = 0, unit = "") => ({
    label,
    value,
    min,
    max,
    step,
    unit,
  });
  const select = (label, value, options) => ({ label, value, options });
  const level = numeric("Refinement level", 9, 14);
  const precision = numeric("Policy precision γ", 1, 4, 0.05);
  const beta = numeric("Discount β", 0.99, 0.999, 0.001);
  const examples = {
    "near-line": "Perturbed line",
    line: "Line",
    square: "Square",
    center: "Square with center",
    pentagon: "Pentagon",
    octagon: "Octagon",
    simplex: "Simplex",
    duplicates: "Repeated reports",
  };
  return {
    observations: {
      title: "When finer bins change the policy",
      tab: "Observation",
      subtitle:
        "Two policies see the same interval. Give its right half narrower bins and compare their odds before and after correcting for cell volume.",
      guide: "observation-limit.md",
      theorem: "FEP.ObservationLimit.raw_logOdds_bias",
      controls: {
        level,
        extra: select("Right half", "1", {
          0: "Equal widths",
          1: "Twice as many bins",
          2: "Four times as many bins",
        }),
        precision,
      },
      run: (p) => model.continuousExample(p.level, Number(p.extra), p.precision),
      presets: {
        "Equal widths": { extra: "0" },
        "Reverse the choice": {},
        "Remove score effects": { precision: 0 },
      },
      assumption:
        "Uniform preference density on [0,1). The likelihood rows are 1 ± ¾(2x−1). The first state has weight 5/6 under A and 1/6 under B. Prior odds are 11 to 10 for A. Reflection makes the continuous information terms agree.",
      derivation:
        "For each policy compute finite mutual information from cell integrals. The raw score adds expected negative log width. Adding expected log width leaves minus mutual information. A lands on the right with probability 5/8 and B with 3/8. Each extra split there subtracts γ log(2)/4 from the raw log odds relative to the corrected odds.",
      scope:
        "Lean proves the bias identity and the general limit for positive densities. This affine example uses interval integration and floating-point arithmetic.",
    },
    resolution: {
      title: "How fine must a sensor be?",
      tab: "Resolution",
      subtitle:
        "Choose a target for the absolute gap in normalized lifetime loss. Find the coarsest dyadic grid that the bound can certify, or see why no finite refinement suffices.",
      guide: "resolution-to-return.md",
      theorem: "FEP.ResolutionToReturn.inverse_iff",
      controls: {
        level: { ...level, max: 36 },
        precision,
        beta,
        charge: numeric("Execution charge c", 0, 0.01, 0.00001),
        target: numeric("Target gap τ", 0.05, 1, 0.001),
      },
      run: (p) => model.resolutionPlan(p.beta, p.charge, p.target, 12 * p.precision, p.level),
      presets: {
        "Just sufficient": { level: 13 },
        "Execution bottleneck": { charge: 0.001 },
        "Zero precision": { precision: 0 },
      },
      assumption:
        "At every history the two planners share the same model, prior and precision. For the interval example the log preference is constant and both log likelihoods have Lipschitz constant at most 6. The uniform score error is at most 12 times the widest cell. Execution has a separate charge of at most c at every action and belief.",
      derivation:
        "With x = 12γd, action overlap is at least 2/(1 + exp x). Substitute this into the discounted bound. For τ < β the certificate can reach τ only if βc ≤ τ(1−β). The remaining allowance bounds x by log(1 + 2[τ(1−β)−βc]/[β−τ]). The coarsest passing level uses d = 2 to the power −(level + 1).",
      scope:
        "The inverse test is exact for this upper bound. An inconclusive bound does not prove that the particular system exceeds the target.",
    },
    scaling: {
      title: "Can accuracy keep up with the horizon?",
      tab: "Scaling",
      subtitle:
        "Lengthen the discounted execution horizon by factors of ten. Vary how quickly each error shrinks and see whether the lifetime guarantee tends to zero.",
      guide: "resolution-to-return.md",
      theorem: "FEP.ResolutionToReturn.vanishing_iff",
      controls: {
        decade: numeric("Horizon exponent n", 4, 12),
        a: numeric("Planning exponent a", 1, 2, 0.05),
        b: numeric("Execution exponent b", 1, 2, 0.05),
        kappa: numeric("Planning amplitude κ", 0.25, 1, 0.05),
        eta: numeric("Execution amplitude η", 0.1, 1, 0.05),
      },
      run: (p) => model.scalingExample(p.kappa, p.eta, p.a, p.b, p.decade),
      presets: {
        "Critical rates": {},
        "Faster decay": { a: 1.25, b: 1.25 },
        "Slow execution": { a: 1.25, b: 0.75 },
      },
      assumption:
        "Take h = 1−β = 10⁻ⁿ. The effective horizon is 1/h. Set the scaled planning score error x to log(1 + 2κhᵃ) and the execution charge to ηhᵇ. Amplitudes and exponents are nonnegative.",
      derivation:
        "The guarantee simplifies to β times the smaller of one and (κhᵃ + ηhᵇ)/(h + κhᵃ). For a = b = 1 the fraction stays at (κ + η)/(1 + κ). Faster decay makes that contribution disappear. A nonzero term with exponent below one drives the capped bound to one.",
      scope:
        "Lean proves the critical identity and the vanishing criterion for the bound. The displayed power laws specialize those results. A large upper bound can coexist with a small actual loss.",
    },
    feedback: {
      title: "What survives a complete reset?",
      tab: "Memory",
      subtitle:
        "Both systems return to state zero after every action. Change how often they agree, then compare a loss that remembers the history with a state-only loss.",
      guide: "discounted-control.md",
      theorem: "FEP.DiscountedControl.Memory.sharp_reset",
      controls: {
        beta,
        overlap: numeric("Probability of action zero ρ", 0.99, 1, 0.001),
        depth: numeric("Terms in the prefix", 100, 500),
      },
      run: (p) => model.resetExample(p.beta, p.overlap, p.depth),
      presets: {
        "One percent disagreement": {},
        "Same actions": { overlap: 1 },
        "No future weight": { beta: 0 },
      },
      assumption:
        "The original policy always chooses zero. The replacement chooses zero independently with probability ρ at each step. Reports are constant, physical transitions reset to zero, reconstruction is exact and both systems start together.",
      derivation:
        "Pay one if every action so far was zero. At step n the expectations are 1 and ρⁿ. The gap in normalized returns is β(1−ρ)/(1−βρ). A prefix of N terms starts at n = 0 and ends at n = N−1. The difference of omitted returns has magnitude at most βᴺ in normalized units.",
      scope:
        "The reset example attains the zero-charge bound for history-dependent losses. Every state-only expectation agrees in this particular model.",
    },
    design: {
      title: "How much is one more test worth?",
      tab: "Test design",
      subtitle:
        "Choose a posterior table and a test budget. Inspect the best achievable margin and the signs that distinguish every pair of occupied beliefs.",
      guide: "decision-certificates.md",
      theorem: "FEP.DecisionCertificates.nearLine_best",
      controls: {
        example: select("Posterior table", "near-line", examples),
        budget: numeric("Available tests", 3, 7),
      },
      run: (p) => model.menuExample(tables[p.example], p.budget),
      presets: {
        "Minimum menu": {},
        "Redesign with four": { budget: 4 },
        "Undo the perturbation": { example: "line" },
      },
      assumption:
        "Each test compares two actions with costs in [0,1]. At each positive-mass posterior the sign of the expected cost difference selects the cheaper action. Zero-mass reports are removed and identical beliefs share one row.",
      derivation:
        "Every row needs a distinct sign code. The objective is the smallest absolute score over all rows and tests. Each new budget permits a completely redesigned menu. Appending tests to a fixed menu cannot raise its minimum. A hard pair bounds the gap for every budget.",
      scope:
        "Entries are exact solver outputs for the named tables. Lean proves the documented optima for the line, perturbed line and three-state square. Other tables are independently checked finite computations.",
    },
    geometry: {
      title: "Same count, different geometry",
      tab: "Calibration",
      subtitle:
        "Merge four distinct beliefs through pairs of biased reports. Compare the average variation C to the best binary risk increase T.",
      guide: "geometric-calibration.md",
      theorem: "FEP.SquareCalibration.lower",
      controls: {
        shape: select("Four-state geometry", "square", {
          square: "Noisy square",
          simplex: "Pure states",
        }),
        radius: numeric("Square radius r", 0.6, 1, 0.01),
        ratio: numeric("Column mass ratio R", 9, 100, 1, 1),
      },
      run: (p) => model.calibrationExample(p.shape, p.radius, p.ratio),
      presets: {
        "Full support": {},
        "Pure beliefs": { shape: "simplex" },
        "Coincident beliefs": { radius: 0 },
      },
      assumption:
        "The reports have equal mass. For pure states use all six pairs. For the square use the two diagonals. Each pair supplies two private columns with relative masses (1,R) and (R,1). Each column is equally likely. The square has four states here. The test design table uses three.",
      derivation:
        "The displayed cut attains the largest risk increase for this symmetric channel. As R grows, the ratio approaches the sharp constant, although both C and T tend to zero. The square has all entries positive exactly when r is below 1. At r = 0 every belief agrees, so the ratio is undefined.",
      scope:
        "Lean proves the upper and lower bounds via weighted columns. The numerical example constructs the associated channel for a uniform report distribution.",
    },
  };
}

// All controls use integer millionths. Recover the canonical decimal point on
// that grid and reject nearby floats, especially at integer and rate boundaries.
export function parameters(study, overrides = {}) {
  if (!overrides || typeof overrides !== "object" || Array.isArray(overrides))
    throw Error("Invalid settings");
  const out = {};
  for (const k of Object.keys(overrides)) {
    if (!Object.hasOwn(study.controls, k)) throw Error(`Unknown setting: ${k}`);
  }
  for (const [k, c] of Object.entries(study.controls)) {
    const value = Object.hasOwn(overrides, k) ? overrides[k] : c.value;
    if (c.options) {
      if (typeof value !== "string" || !Object.hasOwn(c.options, value))
        throw Error(`Invalid choice: ${k}`);
    } else if (
      !Number.isFinite(value) ||
      value < c.min ||
      value > c.max ||
      value !==
        (c.min * 1e6 + Math.round((value - c.min) / c.step) * Math.round(c.step * 1e6)) / 1e6
    ) {
      throw Error(`Invalid value: ${k}`);
    }
    out[k] = value;
  }
  return out;
}

export function theoremFor(study, p) {
  if (Object.hasOwn(p, "target")) {
    if (p.target >= p.beta) return "FEP.ResolutionToReturn.certificate_range";
    if (p.precision === 0) return "FEP.ResolutionToReturn.zero_slope_iff";
  }
  if (p.shape === "square" && p.radius === 0) return "FEP.SquareCalibration.upper";
  if (p.shape === "simplex") return "FEP.GeometricCalibration.simplex_upper";
  if (p.example) {
    const selected = { "near-line": "nearLine_curve", line: "line_curve", square: "square_curve" };
    return "FEP.DecisionFrontier." + (selected[p.example] ?? "saturation");
  }
  return study.theorem;
}

export function snapshot(catalog, id, settings, edition) {
  if (typeof id !== "string" || !Object.hasOwn(catalog, id)) throw Error("Unknown experiment");
  const study = catalog[id],
    p = parameters(study, settings);
  return {
    schema: "fep-workbench/v1",
    edition,
    experiment: id,
    parameters: p,
    theorem: theoremFor(study, p),
    evidence: "numerical",
    result: study.run(p),
  };
}

function equivalent(x, y, key = "") {
  if (x === y) return true;
  if (typeof x === "number" && typeof y === "number") {
    if (!Number.isFinite(y) || Number.isInteger(x) || Math.sign(x) !== Math.sign(y)) return false;
    // The observation error is a difference of nearly equal log integrals.
    const scale = key === "maxError" ? 1 : Math.abs(x);
    return Math.abs(x - y) <= 2e-12 * scale;
  }
  if (x === null || y === null || typeof x !== "object" || typeof y !== "object") return false;
  return (
    Array.isArray(x) === Array.isArray(y) &&
    Object.keys(x).length === Object.keys(y).length &&
    Object.keys(x).every((k) => Object.hasOwn(y, k) && equivalent(x[k], y[k], k))
  );
}
export function checkCase(catalog, saved, edition) {
  if (!saved || saved.edition !== edition) throw Error("Case and reader use different editions");
  const rebuilt = snapshot(catalog, saved.experiment, saved.parameters, edition);
  if (
    !equivalent(rebuilt, saved) ||
    Object.entries(rebuilt.parameters).some(([k, v]) => saved.parameters[k] !== v)
  )
    throw Error("Case does not match local recomputation");
  return rebuilt;
}
