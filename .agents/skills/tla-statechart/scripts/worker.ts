import { Buffer } from "node:buffer";
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { inspect } from "node:util";
import { checkTlaLean, messageOf } from "./frontends/tla-lean.ts";
import { checkView } from "./frontends/view.ts";
import { compile } from "./pipeline.ts";

const [stage, specFile, configFile, viewFile, chartBudgetArg, maxStatesArg] = process.argv.slice(2);

try {
  const view = checkView(
    viewFile ? await import(pathToFileURL(path.resolve(viewFile)).href) : {},
    inspect,
  );
  const result = await checkTlaLean(specFile, {
    configFile: configFile || undefined,
    chartBudget: chartBudgetArg ? Number(chartBudgetArg) : undefined,
    maxStates: maxStatesArg ? Number(maxStatesArg) : undefined,
  });
  const { files, exit } = compile(result, view);
  const draft = path.join(stage, "draft");
  fs.mkdirSync(draft);
  for (const [name, parts] of files) {
    const fd = fs.openSync(path.join(draft, name), "wx");
    try {
      for (const part of parts)
        fs.writeSync(fd, typeof part === "string" ? Buffer.from(part) : part);
      fs.writeSync(fd, "\n");
    } finally {
      fs.closeSync(fd);
    }
  }
  fs.renameSync(draft, path.join(stage, "done"));
  process.exit(exit);
} catch (error) {
  console.error(messageOf(error));
  process.exit(2);
}
